import Invariance.Mossel.MIST.Transfer.FromSmoothedBounds

/-!
# Last step of the two-function Majority Is Stablest bound

The last, deterministic step of the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise
correlation of functions" (MIST, Majority Is Stablest, in Lean names). A smoothing lemma compares
the original finite product `E[f g]` with the product of smoothed functions (error `ε/2`, means
preserved), and the smoothed invariance theorem (Theorem 4.2) together with Borell's theorem give
the two-sided bound for the smoothed pair with error `ε/2`. Together these give the two-sided
bound for `(f, g)` with error `ε`.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/--
The two-sided bound `stabThrMin₂ ρ E[f] E[g] - ε ≤ E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + ε` from a
smoothing of `(f, g)` into `[0, 1]`-valued functions that preserves the means and changes `E[f g]`
by at most `ε/2`, together with replacement data for the smoothed upper and lower pairs whose
`χ` and `ζ` errors satisfy power-law bounds `Cχ τ^{cχ γ / K}`, `Cζ τ^{cζ γ / K}` (with `τ` below
the corresponding thresholds), whose mean errors are at most `(ε/2)/8`, and whose clamped
products satisfy the `stabThrMax₂` bound.
-/
theorem twoFunctionTwoSided_of_smoothing_and_smoothedTruncProduct_powerLawBounds
    (p : FiniteProbabilityMass Ω)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ ε τ γ K cχ Cχ cζ Cζ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hcχ : 0 < cχ) (hCχ : 0 < Cχ)
    (hcζ : 0 < cζ) (hCζ : 0 < Cζ)
    (hγ : 0 < γ) (hK : 0 < K)
    (hτχ : τ ≤ (((ε / 2) / 2) / Cχ) ^ (K / (cχ * γ)))
    (hτζ : τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / Cζ) ^ (K / (cζ * γ)))
    (f g smoothedF smoothedG : Ω → ℝ)
    (replUpper replLower : Γ → Fin 2 → ℝ)
    (hsmoothedF : ∀ ω : Ω, 0 ≤ smoothedF ω ∧ smoothedF ω ≤ 1)
    (hsmoothedG : ∀ ω : Ω, 0 ≤ smoothedG ω ∧ smoothedG ω ≤ 1)
    (hsmoothProduct :
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)| ≤ ε / 2)
    (hmeanF : p.avg smoothedF = p.avg f)
    (hmeanG : p.avg smoothedG = p.avg g)
    (hχUpper :
      |p.avg (fun ω : Ω => truncProd (pairVector smoothedF smoothedG ω)) -
          rUpper.avg (fun γ : Γ => truncProd (replUpper γ))|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζUpperDiff :
      |p.avg (fun ω : Ω => trunc (pairVector smoothedF smoothedG ω)) -
          rUpper.avg (fun γ : Γ => trunc (replUpper γ))|
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hmeanUpper₀ :
      |p.avg smoothedF - rUpper.avg (fun γ : Γ => replUpper γ 0)| ≤ (ε / 2) / 8)
    (hmeanUpper₁ :
      |p.avg smoothedG - rUpper.avg (fun γ : Γ => replUpper γ 1)| ≤ (ε / 2) / 8)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0) * clamp01 (replUpper γ 1))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0)))
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 1))))
    (hχLower :
      |p.avg (fun ω : Ω => truncProd (complementPairVector smoothedF smoothedG ω)) -
          rLower.avg (fun γ : Γ => truncProd (replLower γ))|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζLowerDiff :
      |p.avg (fun ω : Ω => trunc (complementPairVector smoothedF smoothedG ω)) -
          rLower.avg (fun γ : Γ => trunc (replLower γ))|
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hmeanLower₀ :
      |p.avg smoothedF - rLower.avg (fun γ : Γ => replLower γ 0)| ≤ (ε / 2) / 8)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          rLower.avg (fun γ : Γ => replLower γ 1)| ≤ (ε / 2) / 8)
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
  have hεhalf : 0 < ε / 2 := by
    positivity
  have hsmoothed :=
    twoMassTwoFunctionTwoSided_of_smoothedTruncProduct_powerLawBounds
      p rUpper rLower hρ hεhalf hτ0 hcχ hCχ hcζ hCζ hγ hK
      hτχ hτζ smoothedF smoothedG replUpper replLower
      hsmoothedF hsmoothedG hχUpper hζUpperDiff hmeanUpper₀ hmeanUpper₁
      hclampedUpper hχLower hζLowerDiff hmeanLower₀ hmeanLower₁ hclampedLower
  have hlowerSmoothed :
      stabThrMin₂ ρ (p.avg f) (p.avg g) - ε / 2
        ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) := by
    simpa [hmeanF, hmeanG] using hsmoothed.1
  have hupperSmoothed :
      p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)
        ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε / 2 := by
    simpa [hmeanF, hmeanG] using hsmoothed.2
  have hproductLower :
      p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) - ε / 2
        ≤ p.avg (fun ω : Ω => f ω * g ω) := by
    have habs :
        |p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
            p.avg (fun ω : Ω => f ω * g ω)| ≤ ε / 2 := by
      rwa [abs_sub_comm] at hsmoothProduct
    have hle_abs :
        p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
            p.avg (fun ω : Ω => f ω * g ω)
          ≤
        |p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
            p.avg (fun ω : Ω => f ω * g ω)| :=
      le_abs_self _
    linarith
  have hproductUpper :
      p.avg (fun ω : Ω => f ω * g ω)
        ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) + ε / 2 := by
    have hle_abs :
        p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)
          ≤
        |p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)| :=
      le_abs_self _
    linarith
  constructor
  · calc
      stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
          ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) - ε / 2 := by
          linarith
      _ ≤ p.avg (fun ω : Ω => f ω * g ω) := hproductLower
  · calc
      p.avg (fun ω : Ω => f ω * g ω)
          ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) + ε / 2 :=
          hproductUpper
      _ ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
          linarith

/--
Version of `twoFunctionTwoSided_of_smoothing_and_smoothedTruncProduct_powerLawBounds` with separate
power-law constants for the upper and lower `χ` and `ζ` errors, so that the four applications of
Theorem 4.2 need not share one pair of constants.
-/
theorem twoFunctionTwoSided_of_smoothing_and_smoothedTruncProduct_separatePowerLawBounds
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
    (hτχUpper : τ ≤ (((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)))
    (hτζUpper :
      τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
        (K / (cζUpper * γ)))
    (hτχLower : τ ≤ (((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)))
    (hτζLower :
      τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
        (K / (cζLower * γ)))
    (f g smoothedF smoothedG : Ω → ℝ)
    (replUpper replLower : Γ → Fin 2 → ℝ)
    (hsmoothedF : ∀ ω : Ω, 0 ≤ smoothedF ω ∧ smoothedF ω ≤ 1)
    (hsmoothedG : ∀ ω : Ω, 0 ≤ smoothedG ω ∧ smoothedG ω ≤ 1)
    (hsmoothProduct :
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)| ≤ ε / 2)
    (hmeanF : p.avg smoothedF = p.avg f)
    (hmeanG : p.avg smoothedG = p.avg g)
    (hχUpper :
      |p.avg (fun ω : Ω => truncProd (pairVector smoothedF smoothedG ω)) -
          rUpper.avg (fun γ : Γ => truncProd (replUpper γ))|
        ≤ CχUpper * τ ^ (cχUpper * γ / K))
    (hζUpperDiff :
      |p.avg (fun ω : Ω => trunc (pairVector smoothedF smoothedG ω)) -
          rUpper.avg (fun γ : Γ => trunc (replUpper γ))|
        ≤ CζUpper * τ ^ (cζUpper * γ / K))
    (hmeanUpper₀ :
      |p.avg smoothedF - rUpper.avg (fun γ : Γ => replUpper γ 0)| ≤ (ε / 2) / 8)
    (hmeanUpper₁ :
      |p.avg smoothedG - rUpper.avg (fun γ : Γ => replUpper γ 1)| ≤ (ε / 2) / 8)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0) * clamp01 (replUpper γ 1))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0)))
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 1))))
    (hχLower :
      |p.avg (fun ω : Ω => truncProd (complementPairVector smoothedF smoothedG ω)) -
          rLower.avg (fun γ : Γ => truncProd (replLower γ))|
        ≤ CχLower * τ ^ (cχLower * γ / K))
    (hζLowerDiff :
      |p.avg (fun ω : Ω => trunc (complementPairVector smoothedF smoothedG ω)) -
          rLower.avg (fun γ : Γ => trunc (replLower γ))|
        ≤ CζLower * τ ^ (cζLower * γ / K))
    (hmeanLower₀ :
      |p.avg smoothedF - rLower.avg (fun γ : Γ => replLower γ 0)| ≤ (ε / 2) / 8)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - smoothedG ω) -
          rLower.avg (fun γ : Γ => replLower γ 1)| ≤ (ε / 2) / 8)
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
  have hεhalf : 0 < ε / 2 := by
    positivity
  have hsmoothed :=
    twoMassTwoFunctionTwoSided_of_smoothedTruncProduct_separatePowerLawBounds
      p rUpper rLower hρ hεhalf hτ0
      hcχUpper hCχUpper hcζUpper hCζUpper
      hcχLower hCχLower hcζLower hCζLower
      hγ hK hτχUpper hτζUpper hτχLower hτζLower
      smoothedF smoothedG replUpper replLower hsmoothedF hsmoothedG
      hχUpper hζUpperDiff hmeanUpper₀ hmeanUpper₁ hclampedUpper
      hχLower hζLowerDiff hmeanLower₀ hmeanLower₁ hclampedLower
  have hlowerSmoothed :
      stabThrMin₂ ρ (p.avg f) (p.avg g) - ε / 2
        ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) := by
    simpa [hmeanF, hmeanG] using hsmoothed.1
  have hupperSmoothed :
      p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)
        ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε / 2 := by
    simpa [hmeanF, hmeanG] using hsmoothed.2
  have hproductLower :
      p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) - ε / 2
        ≤ p.avg (fun ω : Ω => f ω * g ω) := by
    have habs :
        |p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
            p.avg (fun ω : Ω => f ω * g ω)| ≤ ε / 2 := by
      rwa [abs_sub_comm] at hsmoothProduct
    have hle_abs :
        p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
            p.avg (fun ω : Ω => f ω * g ω)
          ≤
        |p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) -
            p.avg (fun ω : Ω => f ω * g ω)| :=
      le_abs_self _
    linarith
  have hproductUpper :
      p.avg (fun ω : Ω => f ω * g ω)
        ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) + ε / 2 := by
    have hle_abs :
        p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)
          ≤
        |p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => smoothedF ω * smoothedG ω)| :=
      le_abs_self _
    linarith
  constructor
  · calc
      stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
          ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) - ε / 2 := by
          linarith
      _ ≤ p.avg (fun ω : Ω => f ω * g ω) := hproductLower
  · calc
      p.avg (fun ω : Ω => f ω * g ω)
          ≤ p.avg (fun ω : Ω => smoothedF ω * smoothedG ω) + ε / 2 :=
          hproductUpper
      _ ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
          linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
