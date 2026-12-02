import Invariance.Mossel.MIST.Transfer.TwoMass

/-!
# Transfer of the two-function Gaussian bound through `χ` and `ζ`

This file is the deterministic step that turns invariance estimates of the form given by
Theorem 4.2 of Mossel, "Gaussian bounds for noise correlation of functions", into the two-sided
bound of Theorem 6.3 (a Majority Is Stablest type bound, abbreviated MIST in module names).
A pair of `[0,1]`-valued source functions is averaged under a finite probability mass `p` on `Ω`,
and a replacement pair `repl : Γ → Fin 2 → ℝ` under a second mass `r` on `Γ`. The product
estimate is stated for `χ = truncProd`, the product of the coordinates clamped to `[0,1]`, and
the bound on `ζ = trunc`, the squared distance of `repl γ` to `[0,1]²`, controls the error of
clamping each coordinate (each costs `√ζ` by Cauchy–Schwarz). If the clamped replacement pair
satisfies the Gaussian bound `E[F G] ≤ stabThrMax₂ ρ (E F) (E G)`, the source pair satisfies it
up to the error `truncReplacementTransferError ηχ η₀ η₁ ζ = ηχ + (η₀ + √ζ) + (η₁ + √ζ)`.

## Main results

* `twoMassTwoFunctionUpper_of_truncBounds_clampedReplacement`: the upper bound.
* `twoMassTwoFunctionLower_of_complementTruncBounds_clampedReplacement`: the lower bound, from
  the upper bound applied to `(f, 1 - g)`.
* `twoMassTwoFunctionTwoSided_of_truncBounds_powerLawBudget`: both bounds with error `ε`, when
  the `χ` and `ζ` errors are power laws `C τ^(cγ/K)` in the influence parameter `τ` and `τ` is
  small enough.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/-- The total error `ηχ + (η₀ + √ζ) + (η₁ + √ζ)` of the transfer: `ηχ` bounds the `χ` product
estimate, `η₀, η₁` the two mean estimates, and `√ζ` the clamping error of each coordinate. -/
def truncReplacementTransferError (ηχ η₀ η₁ ζ : ℝ) : ℝ :=
  ηχ + (η₀ + Real.sqrt ζ) + (η₁ + Real.sqrt ζ)

/--
The transfer error is at most `ε` when `ηχ ≤ ε/2`, `η₀, η₁ ≤ ε/8` and `ζ ≤ (ε/8)²`.
-/
theorem truncReplacementTransferError_le_of_quadratic_zeta_budget
    {ηχ η₀ η₁ ζ ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hχ : ηχ ≤ ε / 2)
    (h₀ : η₀ ≤ ε / 8)
    (h₁ : η₁ ≤ ε / 8)
    (hζ : ζ ≤ (ε / 8) ^ (2 : ℕ)) :
    truncReplacementTransferError ηχ η₀ η₁ ζ ≤ ε := by
  have hε8_nonneg : 0 ≤ ε / 8 := by positivity
  have hsqrt_le :
      Real.sqrt ζ ≤ ε / 8 := by
    have h := Real.sqrt_le_sqrt hζ
    have hsqrt_sq : Real.sqrt ((ε / 8) ^ (2 : ℕ)) = ε / 8 := by
      rw [Real.sqrt_sq_eq_abs]
      exact abs_of_nonneg hε8_nonneg
    simpa [hsqrt_sq] using h
  unfold truncReplacementTransferError
  nlinarith

/--
Upper transfer when the product is already compared with the clamped replacement product: if
`|E_p[f g] - E_r[clamp F · clamp G]| ≤ ηprod`, the means of `f, g` are within `ηf, ηg` of those of
`clamp F, clamp G`, and the clamped pair satisfies `E[F G] ≤ stabThrMax₂ ρ (E F) (E G)`, then
`E_p[f g] ≤ stabThrMax₂ ρ (E_p f) (E_p g) + (ηprod + ηf + ηg)`. The proof uses the Lipschitz
bound for `stabThrMax₂` in each argument.
-/
theorem twoMassTwoFunctionUpper_of_clampedReplacement
    (p : FiniteProbabilityMass Ω) (r : FiniteProbabilityMass Γ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ) (replF replG : Γ → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprod ηf ηg : ℝ}
    (hprod :
      |p.avg (fun ω : Ω => f ω * g ω) -
          r.avg (fun γ : Γ => clamp01 (replF γ) * clamp01 (replG γ))| ≤ ηprod)
    (hfmean :
      |p.avg f - r.avg (fun γ : Γ => clamp01 (replF γ))| ≤ ηf)
    (hgmean :
      |p.avg g - r.avg (fun γ : Γ => clamp01 (replG γ))| ≤ ηg)
    (hclamped_upper :
      r.avg (fun γ : Γ => clamp01 (replF γ) * clamp01 (replG γ))
        ≤
      stabThrMax₂ ρ
        (r.avg (fun γ : Γ => clamp01 (replF γ)))
        (r.avg (fun γ : Γ => clamp01 (replG γ)))) :
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + (ηprod + ηf + ηg) := by
  let Fc : Γ → ℝ := fun γ => clamp01 (replF γ)
  let Gc : Γ → ℝ := fun γ => clamp01 (replG γ)
  have hFc : ∀ γ : Γ, 0 ≤ Fc γ ∧ Fc γ ≤ 1 := fun γ =>
    clamp01_mem_Icc (replF γ)
  have hGc : ∀ γ : Γ, 0 ≤ Gc γ ∧ Gc γ ≤ 1 := fun γ =>
    clamp01_mem_Icc (replG γ)
  have hfavg : 0 ≤ p.avg f ∧ p.avg f ≤ 1 :=
    avg_mem_Icc p f hf
  have hgavg : 0 ≤ p.avg g ∧ p.avg g ≤ 1 :=
    avg_mem_Icc p g hg
  have hFcavg : 0 ≤ r.avg Fc ∧ r.avg Fc ≤ 1 :=
    avg_mem_Icc r Fc hFc
  have hGcavg : 0 ≤ r.avg Gc ∧ r.avg Gc ≤ 1 :=
    avg_mem_Icc r Gc hGc
  have hprod' :
      |p.avg (fun ω : Ω => f ω * g ω) -
          r.avg (fun γ : Γ => Fc γ * Gc γ)| ≤ ηprod := by
    simpa [Fc, Gc] using hprod
  have hfmean' : |p.avg f - r.avg Fc| ≤ ηf := by
    simpa [Fc] using hfmean
  have hgmean' : |p.avg g - r.avg Gc| ≤ ηg := by
    simpa [Gc] using hgmean
  have hfmean_symm : |r.avg Fc - p.avg f| ≤ ηf := by
    rw [abs_sub_comm]
    exact hfmean'
  have hgmean_symm : |r.avg Gc - p.avg g| ≤ ηg := by
    rw [abs_sub_comm]
    exact hgmean'
  have hsource_le :
      p.avg (fun ω : Ω => f ω * g ω)
        ≤ r.avg (fun γ : Γ => Fc γ * Gc γ) + ηprod := by
    have hle_abs :
        p.avg (fun ω : Ω => f ω * g ω) -
            r.avg (fun γ : Γ => Fc γ * Gc γ)
          ≤
        |p.avg (fun ω : Ω => f ω * g ω) -
            r.avg (fun γ : Γ => Fc γ * Gc γ)| :=
      le_abs_self _
    linarith
  have hclamped_upper' :
      r.avg (fun γ : Γ => Fc γ * Gc γ)
        ≤ stabThrMax₂ ρ (r.avg Fc) (r.avg Gc) := by
    simpa [Fc, Gc] using hclamped_upper
  have hfirst_lip :=
    stabThrMax₂_lipschitz_first
      (ρ := ρ) (a := r.avg Fc) (b := p.avg f) (ν := r.avg Gc)
      hρ hFcavg hfavg hGcavg
  have hfirst :
      stabThrMax₂ ρ (r.avg Fc) (r.avg Gc)
        ≤ stabThrMax₂ ρ (p.avg f) (r.avg Gc) + ηf := by
    have hle_abs :
        stabThrMax₂ ρ (r.avg Fc) (r.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (r.avg Gc)
          ≤
        |stabThrMax₂ ρ (r.avg Fc) (r.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (r.avg Gc)| :=
      le_abs_self _
    linarith
  have hsecond_lip :=
    stabThrMax₂_lipschitz_second
      (ρ := ρ) (μ := p.avg f) (a := r.avg Gc) (b := p.avg g)
      hρ hfavg hGcavg hgavg
  have hsecond :
      stabThrMax₂ ρ (p.avg f) (r.avg Gc)
        ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ηg := by
    have hle_abs :
        stabThrMax₂ ρ (p.avg f) (r.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (p.avg g)
          ≤
        |stabThrMax₂ ρ (p.avg f) (r.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (p.avg g)| :=
      le_abs_self _
    linarith
  linarith

/--
Upper transfer from bounds of the form given by Theorem 4.2: an `ηχ` bound on the difference of
the `χ = truncProd` averages, `E_r[ζ(repl)] ≤ ζ`, and `η₀, η₁` bounds on the differences of the
coordinate means. If the clamped replacement pair satisfies the Gaussian upper bound, then
`E_p[f₀ f₁] ≤ stabThrMax₂ ρ (E_p f₀) (E_p f₁) + truncReplacementTransferError ηχ η₀ η₁ ζ`.
-/
theorem twoMassTwoFunctionUpper_of_truncBounds_clampedReplacement
    (p : FiniteProbabilityMass Ω) (r : FiniteProbabilityMass Γ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (source : Ω → Fin 2 → ℝ) (repl : Γ → Fin 2 → ℝ)
    (hsource : ∀ ω : Ω, ∀ i : Fin 2, 0 ≤ source ω i ∧ source ω i ≤ 1)
    {ηχ η₀ η₁ ζ : ℝ}
    (hχ :
      |p.avg (fun ω : Ω => truncProd (source ω)) -
          r.avg (fun γ : Γ => truncProd (repl γ))| ≤ ηχ)
    (hζ : r.avg (fun γ : Γ => trunc (repl γ)) ≤ ζ)
    (hmean₀ :
      |p.avg (fun ω : Ω => source ω 0) -
          r.avg (fun γ : Γ => repl γ 0)| ≤ η₀)
    (hmean₁ :
      |p.avg (fun ω : Ω => source ω 1) -
          r.avg (fun γ : Γ => repl γ 1)| ≤ η₁)
    (hclamped_upper :
      r.avg (fun γ : Γ => clamp01 (repl γ 0) * clamp01 (repl γ 1))
        ≤
      stabThrMax₂ ρ
        (r.avg (fun γ : Γ => clamp01 (repl γ 0)))
        (r.avg (fun γ : Γ => clamp01 (repl γ 1)))) :
    p.avg (fun ω : Ω => source ω 0 * source ω 1)
      ≤
    stabThrMax₂ ρ
        (p.avg (fun ω : Ω => source ω 0))
        (p.avg (fun ω : Ω => source ω 1)) +
      truncReplacementTransferError ηχ η₀ η₁ ζ := by
  have hsource_prod :
      p.avg (fun ω : Ω => truncProd (source ω)) =
        p.avg (fun ω : Ω => source ω 0 * source ω 1) := by
    rw [avg_truncProd_eq_avg_product_of_mem_Icc p source hsource]
    congr 1
    funext ω
    simp [Fin.prod_univ_two]
  have hrepl_prod :
      r.avg (fun γ : Γ => truncProd (repl γ)) =
        r.avg (fun γ : Γ => clamp01 (repl γ 0) * clamp01 (repl γ 1)) := by
    congr 1
    funext γ
    simp [truncProd, Fin.prod_univ_two]
  have hprod :
      |p.avg (fun ω : Ω => source ω 0 * source ω 1) -
          r.avg (fun γ : Γ => clamp01 (repl γ 0) * clamp01 (repl γ 1))| ≤ ηχ := by
    simpa [hsource_prod, hrepl_prod] using hχ
  have hζ₀ :=
    abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le r repl 0 hζ
  have hζ₁ :=
    abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le r repl 1 hζ
  have hmeanClamp₀ :
      |p.avg (fun ω : Ω => source ω 0) -
          r.avg (fun γ : Γ => clamp01 (repl γ 0))|
        ≤ η₀ + Real.sqrt ζ := by
    calc
      |p.avg (fun ω : Ω => source ω 0) -
          r.avg (fun γ : Γ => clamp01 (repl γ 0))|
          =
        |(p.avg (fun ω : Ω => source ω 0) -
            r.avg (fun γ : Γ => repl γ 0)) +
          (r.avg (fun γ : Γ => repl γ 0) -
            r.avg (fun γ : Γ => clamp01 (repl γ 0)))| := by
          congr 1
          ring
      _ ≤
        |p.avg (fun ω : Ω => source ω 0) -
            r.avg (fun γ : Γ => repl γ 0)| +
          |r.avg (fun γ : Γ => repl γ 0) -
            r.avg (fun γ : Γ => clamp01 (repl γ 0))| :=
        abs_add_le _ _
      _ ≤ η₀ + Real.sqrt ζ := by
        linarith
  have hmeanClamp₁ :
      |p.avg (fun ω : Ω => source ω 1) -
          r.avg (fun γ : Γ => clamp01 (repl γ 1))|
        ≤ η₁ + Real.sqrt ζ := by
    calc
      |p.avg (fun ω : Ω => source ω 1) -
          r.avg (fun γ : Γ => clamp01 (repl γ 1))|
          =
        |(p.avg (fun ω : Ω => source ω 1) -
            r.avg (fun γ : Γ => repl γ 1)) +
          (r.avg (fun γ : Γ => repl γ 1) -
            r.avg (fun γ : Γ => clamp01 (repl γ 1)))| := by
          congr 1
          ring
      _ ≤
        |p.avg (fun ω : Ω => source ω 1) -
            r.avg (fun γ : Γ => repl γ 1)| +
          |r.avg (fun γ : Γ => repl γ 1) -
            r.avg (fun γ : Γ => clamp01 (repl γ 1))| :=
        abs_add_le _ _
      _ ≤ η₁ + Real.sqrt ζ := by
        linarith
  have hbase :=
    twoMassTwoFunctionUpper_of_clampedReplacement
      p r hρ
      (fun ω : Ω => source ω 0)
      (fun ω : Ω => source ω 1)
      (fun γ : Γ => repl γ 0)
      (fun γ : Γ => repl γ 1)
      (fun ω => hsource ω 0) (fun ω => hsource ω 1)
      hprod hmeanClamp₀ hmeanClamp₁ hclamped_upper
  simpa [truncReplacementTransferError, add_assoc] using hbase

/-- Lower transfer: from bounds of the form given by Theorem 4.2 for the pair `(f, 1 - g)`
(`complementPairVector`) and the Gaussian upper bound for its clamped replacement,
`stabThrMin₂ ρ (E_p f) (E_p g) - truncReplacementTransferError ηχ η₀ η₁ ζ ≤ E_p[f g]`. -/
theorem twoMassTwoFunctionLower_of_complementTruncBounds_clampedReplacement
    (p : FiniteProbabilityMass Ω) (r : FiniteProbabilityMass Γ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ) (replComp : Γ → Fin 2 → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηχ η₀ η₁ ζ : ℝ}
    (hχ :
      |p.avg (fun ω : Ω => truncProd (complementPairVector f g ω)) -
          r.avg (fun γ : Γ => truncProd (replComp γ))| ≤ ηχ)
    (hζ : r.avg (fun γ : Γ => trunc (replComp γ)) ≤ ζ)
    (hmean₀ :
      |p.avg f - r.avg (fun γ : Γ => replComp γ 0)| ≤ η₀)
    (hmean₁ :
      |p.avg (fun ω : Ω => 1 - g ω) -
          r.avg (fun γ : Γ => replComp γ 1)| ≤ η₁)
    (hclamped_upper :
      r.avg (fun γ : Γ => clamp01 (replComp γ 0) * clamp01 (replComp γ 1))
        ≤
      stabThrMax₂ ρ
        (r.avg (fun γ : Γ => clamp01 (replComp γ 0)))
        (r.avg (fun γ : Γ => clamp01 (replComp γ 1)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) -
        truncReplacementTransferError ηχ η₀ η₁ ζ
      ≤ p.avg (fun ω : Ω => f ω * g ω) := by
  have hsource :
      ∀ ω : Ω, ∀ i : Fin 2,
        0 ≤ complementPairVector f g ω i ∧
          complementPairVector f g ω i ≤ 1 := by
    intro ω i
    fin_cases i
    · simpa [complementPairVector] using hf ω
    · have h := hg ω
      simp [complementPairVector]
      constructor <;> linarith
  have hupper :=
    twoMassTwoFunctionUpper_of_truncBounds_clampedReplacement
      p r hρ (complementPairVector f g) replComp hsource
      hχ hζ hmean₀ hmean₁ hclamped_upper
  have hupperComp :
      p.avg (fun ω : Ω => f ω * (1 - g ω))
        ≤
      stabThrMax₂ ρ (p.avg f) (p.avg (fun ω : Ω => 1 - g ω)) +
        truncReplacementTransferError ηχ η₀ η₁ ζ := by
    simpa [complementPairVector] using hupper
  exact twoFunctionLower_of_complementUpper p f g hupperComp

/-- Two-sided transfer: the upper bound from `χ`/`ζ` bounds for `(f, g)` against `replUpper` and
the lower bound from `χ`/`ζ` bounds for `(f, 1 - g)` against `replLower`, each with its own
transfer error. -/
theorem twoMassTwoFunctionTwoSided_of_truncBounds_clampedReplacement
    (p : FiniteProbabilityMass Ω)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ)
    (replUpper replLower : Γ → Fin 2 → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηχUpper η₀Upper η₁Upper ζUpper : ℝ}
    {ηχLower η₀Lower η₁Lower ζLower : ℝ}
    (hχUpper :
      |p.avg (fun ω : Ω => truncProd (pairVector f g ω)) -
          rUpper.avg (fun γ : Γ => truncProd (replUpper γ))| ≤ ηχUpper)
    (hζUpper : rUpper.avg (fun γ : Γ => trunc (replUpper γ)) ≤ ζUpper)
    (hmeanUpper₀ : |p.avg f - rUpper.avg (fun γ : Γ => replUpper γ 0)| ≤ η₀Upper)
    (hmeanUpper₁ : |p.avg g - rUpper.avg (fun γ : Γ => replUpper γ 1)| ≤ η₁Upper)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0) * clamp01 (replUpper γ 1))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0)))
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 1))))
    (hχLower :
      |p.avg (fun ω : Ω => truncProd (complementPairVector f g ω)) -
          rLower.avg (fun γ : Γ => truncProd (replLower γ))| ≤ ηχLower)
    (hζLower : rLower.avg (fun γ : Γ => trunc (replLower γ)) ≤ ζLower)
    (hmeanLower₀ : |p.avg f - rLower.avg (fun γ : Γ => replLower γ 0)| ≤ η₀Lower)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) -
          rLower.avg (fun γ : Γ => replLower γ 1)| ≤ η₁Lower)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replLower γ 0) * clamp01 (replLower γ 1))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 0)))
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 1)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) -
        truncReplacementTransferError ηχLower η₀Lower η₁Lower ζLower
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) +
        truncReplacementTransferError ηχUpper η₀Upper η₁Upper ζUpper := by
  have hsourceUpper :
      ∀ ω : Ω, ∀ i : Fin 2,
        0 ≤ pairVector f g ω i ∧ pairVector f g ω i ≤ 1 := by
    intro ω i
    fin_cases i
    · simpa [pairVector] using hf ω
    · simpa [pairVector] using hg ω
  constructor
  · exact twoMassTwoFunctionLower_of_complementTruncBounds_clampedReplacement
      p rLower hρ f g replLower hf hg
      hχLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower
  · simpa [pairVector] using
      twoMassTwoFunctionUpper_of_truncBounds_clampedReplacement
        p rUpper hρ (pairVector f g) replUpper hsourceUpper
        hχUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper

/-- Two-sided transfer with a common error: if both transfer errors are at most `ε`, then
`stabThrMin₂ ρ (E f) (E g) - ε ≤ E[f g] ≤ stabThrMax₂ ρ (E f) (E g) + ε`. -/
theorem twoMassTwoFunctionTwoSided_of_truncBounds_errorBudget
    (p : FiniteProbabilityMass Ω)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ ε : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ)
    (replUpper replLower : Γ → Fin 2 → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηχUpper η₀Upper η₁Upper ζUpper : ℝ}
    {ηχLower η₀Lower η₁Lower ζLower : ℝ}
    (hχUpper :
      |p.avg (fun ω : Ω => truncProd (pairVector f g ω)) -
          rUpper.avg (fun γ : Γ => truncProd (replUpper γ))| ≤ ηχUpper)
    (hζUpper : rUpper.avg (fun γ : Γ => trunc (replUpper γ)) ≤ ζUpper)
    (hmeanUpper₀ : |p.avg f - rUpper.avg (fun γ : Γ => replUpper γ 0)| ≤ η₀Upper)
    (hmeanUpper₁ : |p.avg g - rUpper.avg (fun γ : Γ => replUpper γ 1)| ≤ η₁Upper)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0) * clamp01 (replUpper γ 1))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0)))
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 1))))
    (hχLower :
      |p.avg (fun ω : Ω => truncProd (complementPairVector f g ω)) -
          rLower.avg (fun γ : Γ => truncProd (replLower γ))| ≤ ηχLower)
    (hζLower : rLower.avg (fun γ : Γ => trunc (replLower γ)) ≤ ζLower)
    (hmeanLower₀ : |p.avg f - rLower.avg (fun γ : Γ => replLower γ 0)| ≤ η₀Lower)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) -
          rLower.avg (fun γ : Γ => replLower γ 1)| ≤ η₁Lower)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replLower γ 0) * clamp01 (replLower γ 1))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 0)))
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 1))))
    (hupperBudget :
      truncReplacementTransferError ηχUpper η₀Upper η₁Upper ζUpper ≤ ε)
    (hlowerBudget :
      truncReplacementTransferError ηχLower η₀Lower η₁Lower ζLower ≤ ε) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  rcases twoMassTwoFunctionTwoSided_of_truncBounds_clampedReplacement
    p rUpper rLower hρ f g replUpper replLower hf hg
    hχUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hχLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower with
    ⟨hlower, hupper⟩
  constructor <;> linarith

/--
Two-sided transfer with power-law errors: if the `χ` errors are at most `Cχ τ^(cχ γ / K)`, the
`ζ` averages at most `Cζ τ^(cζ γ / K)`, the mean errors at most `ε/8`, and `τ` is below the two
thresholds `((ε/2)/Cχ)^(K/(cχ γ))` and `((ε/8)²/Cζ)^(K/(cζ γ))`, then
`stabThrMin₂ ρ (E f) (E g) - ε ≤ E[f g] ≤ stabThrMax₂ ρ (E f) (E g) + ε`.
-/
theorem twoMassTwoFunctionTwoSided_of_truncBounds_powerLawBudget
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
    (hζUpper :
      rUpper.avg (fun γ : Γ => trunc (replUpper γ))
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
    (hζLower :
      rLower.avg (fun γ : Γ => trunc (replLower γ))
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
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hχ_budget :
      Cχ * τ ^ (cχ * γ / K) ≤ ε / 2 := by
    exact smoothedPowerLaw_error_le hcχ hCχ hγ hK (by positivity) hτ0 hτχ
  have hζ_target_pos : 0 < (ε / 8) ^ (2 : ℕ) := by
    positivity
  have hζ_budget :
      Cζ * τ ^ (cζ * γ / K) ≤ (ε / 8) ^ (2 : ℕ) := by
    exact smoothedPowerLaw_error_le hcζ hCζ hγ hK hζ_target_pos hτ0 hτζ
  exact twoMassTwoFunctionTwoSided_of_truncBounds_errorBudget
    p rUpper rLower hρ f g replUpper replLower hf hg
    hχUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hχLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower
    (truncReplacementTransferError_le_of_quadratic_zeta_budget
      hε0 hχ_budget le_rfl le_rfl hζ_budget)
    (truncReplacementTransferError_le_of_quadratic_zeta_budget
      hε0 hχ_budget le_rfl le_rfl hζ_budget)

end FiniteProbabilityMass

end

end Invariance.Mossel
