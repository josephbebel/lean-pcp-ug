import Invariance.Mossel.MIST.Transfer.PowerBudget

/-!
# Two-function transfer with separate source and replacement distributions

The transfer in `Invariance.Mossel.MIST.Transfer.Smoothed` is stated on a single finite probability
space. In the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of
functions" (MIST, Majority Is Stablest, in Lean names), the source functions live on the original
finite product space while the replacement functions live on a different space (Gaussian or a
finite Gaussian model). This file proves the same transfer from raw replacement products and `ζ`
bounds with separate source and replacement distributions: the upper and lower bounds, the
two-sided bound, and versions with tolerance `ε`, with explicit error bounds and with power-law
errors.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/--
Upper transfer with separate distributions: the source pair `(f, g)` is averaged with `p` and the
replacement pair `(replF, replG)` with `r`. If the finite product and the means are within
`ηprod`, `η₀`, `η₁` of the replacement ones, the replacement has expected `ζ` at most `ζ`, and
the clamped replacement pair satisfies the Borell upper bound, then
`E_p[f g] ≤ stabThrMax₂ ρ E_p[f] E_p[g] + rawReplacementTransferError ηprod η₀ η₁ ζ`.
-/
theorem twoMassTwoFunctionUpper_of_rawReplacementProduct_and_trunc
    (p : FiniteProbabilityMass Ω) (r : FiniteProbabilityMass Γ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ) (replF replG : Γ → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprod η₀ η₁ ζ : ℝ}
    (hrawProd :
      |p.avg (fun ω : Ω => f ω * g ω) -
          r.avg (fun γ : Γ => replF γ * replG γ)| ≤ ηprod)
    (hζ : r.avg (fun γ : Γ => trunc (pairVector replF replG γ)) ≤ ζ)
    (hmean₀ : |p.avg f - r.avg replF| ≤ η₀)
    (hmean₁ : |p.avg g - r.avg replG| ≤ η₁)
    (hclamped_upper :
      r.avg (fun γ : Γ => clamp01 (replF γ) * clamp01 (replG γ))
        ≤
      stabThrMax₂ ρ
        (r.avg (fun γ : Γ => clamp01 (replF γ)))
        (r.avg (fun γ : Γ => clamp01 (replG γ)))) :
    p.avg (fun ω : Ω => f ω * g ω)
      ≤
    stabThrMax₂ ρ (p.avg f) (p.avg g) +
      rawReplacementTransferError ηprod η₀ η₁ ζ := by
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
  have hsec₀ :
      r.secondMoment (fun γ : Γ => replF γ - clamp01 (replF γ)) ≤ ζ := by
    have hcoord :=
      secondMoment_clamp_error_le_avg_trunc r (pairVector replF replG) 0
    simpa [pairVector] using hcoord.trans hζ
  have hsec₁ :
      r.secondMoment (fun γ : Γ => replG γ - clamp01 (replG γ)) ≤ ζ := by
    have hcoord :=
      secondMoment_clamp_error_le_avg_trunc r (pairVector replF replG) 1
    simpa [pairVector] using hcoord.trans hζ
  have hclampProduct :
      |r.avg (fun γ : Γ => replF γ * replG γ) -
          r.avg (fun γ : Γ => Fc γ * Gc γ)|
        ≤ truncPairClampProductError ζ := by
    simpa [Fc, Gc, truncPairClampProductError] using
      abs_avg_mul_sub_avg_clamped_mul_le_of_errorSecondMoments
        r replF replG hsec₀ hsec₁
  have hprod :
      |p.avg (fun ω : Ω => f ω * g ω) -
          r.avg (fun γ : Γ => Fc γ * Gc γ)|
        ≤ ηprod + truncPairClampProductError ζ := by
    calc
      |p.avg (fun ω : Ω => f ω * g ω) -
          r.avg (fun γ : Γ => Fc γ * Gc γ)|
          =
        |(p.avg (fun ω : Ω => f ω * g ω) -
            r.avg (fun γ : Γ => replF γ * replG γ)) +
          (r.avg (fun γ : Γ => replF γ * replG γ) -
            r.avg (fun γ : Γ => Fc γ * Gc γ))| := by
          congr 1
          ring
      _ ≤
        |p.avg (fun ω : Ω => f ω * g ω) -
            r.avg (fun γ : Γ => replF γ * replG γ)| +
          |r.avg (fun γ : Γ => replF γ * replG γ) -
            r.avg (fun γ : Γ => Fc γ * Gc γ)| :=
        abs_add_le _ _
      _ ≤ ηprod + truncPairClampProductError ζ :=
        add_le_add hrawProd hclampProduct
  have hmeanClamp₀ :
      |p.avg f - r.avg Fc| ≤ η₀ + Real.sqrt ζ := by
    have hζ₀ :=
      abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le
        r (pairVector replF replG) 0 hζ
    calc
      |p.avg f - r.avg Fc|
          =
        |(p.avg f - r.avg replF) + (r.avg replF - r.avg Fc)| := by
          congr 1
          ring
      _ ≤ |p.avg f - r.avg replF| + |r.avg replF - r.avg Fc| :=
        abs_add_le _ _
      _ ≤ η₀ + Real.sqrt ζ := by
        simpa [Fc, pairVector] using add_le_add hmean₀ hζ₀
  have hmeanClamp₁ :
      |p.avg g - r.avg Gc| ≤ η₁ + Real.sqrt ζ := by
    have hζ₁ :=
      abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le
        r (pairVector replF replG) 1 hζ
    calc
      |p.avg g - r.avg Gc|
          =
        |(p.avg g - r.avg replG) + (r.avg replG - r.avg Gc)| := by
          congr 1
          ring
      _ ≤ |p.avg g - r.avg replG| + |r.avg replG - r.avg Gc| :=
        abs_add_le _ _
      _ ≤ η₁ + Real.sqrt ζ := by
        simpa [Gc, pairVector] using add_le_add hmean₁ hζ₁
  have hmeanClamp₀_symm :
      |r.avg Fc - p.avg f| ≤ η₀ + Real.sqrt ζ := by
    rw [abs_sub_comm]
    exact hmeanClamp₀
  have hmeanClamp₁_symm :
      |r.avg Gc - p.avg g| ≤ η₁ + Real.sqrt ζ := by
    rw [abs_sub_comm]
    exact hmeanClamp₁
  have hsource_le :
      p.avg (fun ω : Ω => f ω * g ω)
        ≤ r.avg (fun γ : Γ => Fc γ * Gc γ) +
          (ηprod + truncPairClampProductError ζ) := by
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
        ≤ stabThrMax₂ ρ (p.avg f) (r.avg Gc) + (η₀ + Real.sqrt ζ) := by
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
        ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + (η₁ + Real.sqrt ζ) := by
    have hle_abs :
        stabThrMax₂ ρ (p.avg f) (r.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (p.avg g)
          ≤
        |stabThrMax₂ ρ (p.avg f) (r.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (p.avg g)| :=
      le_abs_self _
    linarith
  unfold rawReplacementTransferError
  linarith

/--
Two-mass lower transfer obtained by applying the upper transfer to
`(f, 1 - g)`.
-/
theorem twoMassTwoFunctionLower_of_complementRawReplacementProduct_and_trunc
    (p : FiniteProbabilityMass Ω) (r : FiniteProbabilityMass Γ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ) (replF replCompG : Γ → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprod η₀ η₁ ζ : ℝ}
    (hrawProd :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          r.avg (fun γ : Γ => replF γ * replCompG γ)| ≤ ηprod)
    (hζ : r.avg (fun γ : Γ => trunc (pairVector replF replCompG γ)) ≤ ζ)
    (hmean₀ : |p.avg f - r.avg replF| ≤ η₀)
    (hmean₁ : |p.avg (fun ω : Ω => 1 - g ω) - r.avg replCompG| ≤ η₁)
    (hclamped_upper :
      r.avg (fun γ : Γ => clamp01 (replF γ) * clamp01 (replCompG γ))
        ≤
      stabThrMax₂ ρ
        (r.avg (fun γ : Γ => clamp01 (replF γ)))
        (r.avg (fun γ : Γ => clamp01 (replCompG γ)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) -
        rawReplacementTransferError ηprod η₀ η₁ ζ
      ≤ p.avg (fun ω : Ω => f ω * g ω) := by
  have hgcomp : ∀ ω : Ω, 0 ≤ 1 - g ω ∧ 1 - g ω ≤ 1 := by
    intro ω
    have h := hg ω
    constructor <;> linarith
  have hupper :=
    twoMassTwoFunctionUpper_of_rawReplacementProduct_and_trunc
      p r hρ f (fun ω : Ω => 1 - g ω) replF replCompG
      hf hgcomp hrawProd hζ hmean₀ hmean₁ hclamped_upper
  exact twoFunctionLower_of_complementUpper
    p f g hupper

/--
Two-sided two-mass transfer.  The upper replacement data are for `(f,g)`;
the lower replacement data are for `(f,1-g)`.
-/
theorem twoMassTwoFunctionTwoSided_of_rawReplacementProduct_and_trunc
    (p : FiniteProbabilityMass Ω)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ)
    (replFUpper replGUpper replFLower replCompG : Γ → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprodUpper η₀Upper η₁Upper ζUpper : ℝ}
    {ηprodLower η₀Lower η₁Lower ζLower : ℝ}
    (hrawProdUpper :
      |p.avg (fun ω : Ω => f ω * g ω) -
          rUpper.avg (fun γ : Γ => replFUpper γ * replGUpper γ)|
        ≤ ηprodUpper)
    (hζUpper :
      rUpper.avg (fun γ : Γ => trunc (pairVector replFUpper replGUpper γ))
        ≤ ζUpper)
    (hmeanUpper₀ : |p.avg f - rUpper.avg replFUpper| ≤ η₀Upper)
    (hmeanUpper₁ : |p.avg g - rUpper.avg replGUpper| ≤ η₁Upper)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replFUpper γ) * clamp01 (replGUpper γ))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replFUpper γ)))
        (rUpper.avg (fun γ : Γ => clamp01 (replGUpper γ))))
    (hrawProdLower :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          rLower.avg (fun γ : Γ => replFLower γ * replCompG γ)|
        ≤ ηprodLower)
    (hζLower :
      rLower.avg (fun γ : Γ => trunc (pairVector replFLower replCompG γ))
        ≤ ζLower)
    (hmeanLower₀ : |p.avg f - rLower.avg replFLower| ≤ η₀Lower)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) - rLower.avg replCompG| ≤ η₁Lower)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replFLower γ) * clamp01 (replCompG γ))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replFLower γ)))
        (rLower.avg (fun γ : Γ => clamp01 (replCompG γ)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) -
        rawReplacementTransferError ηprodLower η₀Lower η₁Lower ζLower
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) +
        rawReplacementTransferError ηprodUpper η₀Upper η₁Upper ζUpper := by
  constructor
  · exact twoMassTwoFunctionLower_of_complementRawReplacementProduct_and_trunc
      p rLower hρ f g replFLower replCompG hf hg
      hrawProdLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower
  · exact twoMassTwoFunctionUpper_of_rawReplacementProduct_and_trunc
      p rUpper hρ f g replFUpper replGUpper hf hg
      hrawProdUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper

/-- The two-sided bound with tolerance `ε` for separate distributions: if the upper and the
complemented-lower `rawReplacementTransferError`s are each at most `ε`, then
`stabThrMin₂ ρ E[f] E[g] - ε ≤ E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + ε`. -/
theorem twoMassTwoFunctionTwoSided_of_rawReplacementProduct_and_trunc_errorBudget
    (p : FiniteProbabilityMass Ω)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ ε : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ)
    (replFUpper replGUpper replFLower replCompG : Γ → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprodUpper η₀Upper η₁Upper ζUpper : ℝ}
    {ηprodLower η₀Lower η₁Lower ζLower : ℝ}
    (hrawProdUpper :
      |p.avg (fun ω : Ω => f ω * g ω) -
          rUpper.avg (fun γ : Γ => replFUpper γ * replGUpper γ)|
        ≤ ηprodUpper)
    (hζUpper :
      rUpper.avg (fun γ : Γ => trunc (pairVector replFUpper replGUpper γ))
        ≤ ζUpper)
    (hmeanUpper₀ : |p.avg f - rUpper.avg replFUpper| ≤ η₀Upper)
    (hmeanUpper₁ : |p.avg g - rUpper.avg replGUpper| ≤ η₁Upper)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replFUpper γ) * clamp01 (replGUpper γ))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replFUpper γ)))
        (rUpper.avg (fun γ : Γ => clamp01 (replGUpper γ))))
    (hrawProdLower :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          rLower.avg (fun γ : Γ => replFLower γ * replCompG γ)|
        ≤ ηprodLower)
    (hζLower :
      rLower.avg (fun γ : Γ => trunc (pairVector replFLower replCompG γ))
        ≤ ζLower)
    (hmeanLower₀ : |p.avg f - rLower.avg replFLower| ≤ η₀Lower)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) - rLower.avg replCompG| ≤ η₁Lower)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replFLower γ) * clamp01 (replCompG γ))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replFLower γ)))
        (rLower.avg (fun γ : Γ => clamp01 (replCompG γ))))
    (hupperBudget :
      rawReplacementTransferError ηprodUpper η₀Upper η₁Upper ζUpper ≤ ε)
    (hlowerBudget :
      rawReplacementTransferError ηprodLower η₀Lower η₁Lower ζLower ≤ ε) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  rcases twoMassTwoFunctionTwoSided_of_rawReplacementProduct_and_trunc
    p rUpper rLower hρ f g replFUpper replGUpper replFLower replCompG hf hg
    hrawProdUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hrawProdLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower with
    ⟨hlower, hupper⟩
  constructor <;> linarith

/--
The two-sided bound with separate distributions for `0 ≤ ε ≤ 1`, product errors at most `ε/4`,
mean errors at most `ε/8` and `0 ≤ ζ ≤ (ε/16)²`.
-/
theorem twoMassTwoFunctionTwoSided_of_rawReplacementProduct_and_trunc_quadraticBudget
    (p : FiniteProbabilityMass Ω)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ ε : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (f g : Ω → ℝ)
    (replFUpper replGUpper replFLower replCompG : Γ → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprodUpper η₀Upper η₁Upper ζUpper : ℝ}
    {ηprodLower η₀Lower η₁Lower ζLower : ℝ}
    (hrawProdUpper :
      |p.avg (fun ω : Ω => f ω * g ω) -
          rUpper.avg (fun γ : Γ => replFUpper γ * replGUpper γ)|
        ≤ ηprodUpper)
    (hζUpper :
      rUpper.avg (fun γ : Γ => trunc (pairVector replFUpper replGUpper γ))
        ≤ ζUpper)
    (hmeanUpper₀ : |p.avg f - rUpper.avg replFUpper| ≤ η₀Upper)
    (hmeanUpper₁ : |p.avg g - rUpper.avg replGUpper| ≤ η₁Upper)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replFUpper γ) * clamp01 (replGUpper γ))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replFUpper γ)))
        (rUpper.avg (fun γ : Γ => clamp01 (replGUpper γ))))
    (hrawProdLower :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          rLower.avg (fun γ : Γ => replFLower γ * replCompG γ)|
        ≤ ηprodLower)
    (hζLower :
      rLower.avg (fun γ : Γ => trunc (pairVector replFLower replCompG γ))
        ≤ ζLower)
    (hmeanLower₀ : |p.avg f - rLower.avg replFLower| ≤ η₀Lower)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) - rLower.avg replCompG| ≤ η₁Lower)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replFLower γ) * clamp01 (replCompG γ))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replFLower γ)))
        (rLower.avg (fun γ : Γ => clamp01 (replCompG γ))))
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
  exact twoMassTwoFunctionTwoSided_of_rawReplacementProduct_and_trunc_errorBudget
    p rUpper rLower hρ f g replFUpper replGUpper replFLower replCompG hf hg
    hrawProdUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hrawProdLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower
    (rawReplacementTransferError_le_of_quadratic_zeta_budget
      hε0 hε1 hprodUpper_budget hmeanUpper₀_budget hmeanUpper₁_budget
      hζUpper_nonneg hζUpper_budget)
    (rawReplacementTransferError_le_of_quadratic_zeta_budget
      hε0 hε1 hprodLower_budget hmeanLower₀_budget hmeanLower₁_budget
      hζLower_nonneg hζLower_budget)

/--
The two-sided bound with separate distributions when the product errors are at most
`Cχ τ^{cχ γ / K}`, the `ζ` errors at most `Cζ τ^{cζ γ / K}`, the mean errors at most `ε/8`, and
`τ` is below `((ε/4)/Cχ)^{K/(cχ γ)}` and `((ε/16)²/Cζ)^{K/(cζ γ)}`, with `0 < ε ≤ 1`.
-/
theorem twoMassTwoFunctionTwoSided_of_rawReplacementProduct_and_trunc_powerLawBudget
    (p : FiniteProbabilityMass Ω)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ ε τ γ K cχ Cχ cζ Cζ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ0 : 0 ≤ τ)
    (hcχ : 0 < cχ) (hCχ : 0 < Cχ)
    (hcζ : 0 < cζ) (hCζ : 0 < Cζ)
    (hγ : 0 < γ) (hK : 0 < K)
    (hτχ : τ ≤ ((ε / 4) / Cχ) ^ (K / (cχ * γ)))
    (hτζ : τ ≤ (((ε / 16) ^ (2 : ℕ)) / Cζ) ^ (K / (cζ * γ)))
    (f g : Ω → ℝ)
    (replFUpper replGUpper replFLower replCompG : Γ → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hrawProdUpper :
      |p.avg (fun ω : Ω => f ω * g ω) -
          rUpper.avg (fun γ : Γ => replFUpper γ * replGUpper γ)|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζUpper :
      rUpper.avg (fun γ : Γ => trunc (pairVector replFUpper replGUpper γ))
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hmeanUpper₀ : |p.avg f - rUpper.avg replFUpper| ≤ ε / 8)
    (hmeanUpper₁ : |p.avg g - rUpper.avg replGUpper| ≤ ε / 8)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replFUpper γ) * clamp01 (replGUpper γ))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replFUpper γ)))
        (rUpper.avg (fun γ : Γ => clamp01 (replGUpper γ))))
    (hrawProdLower :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          rLower.avg (fun γ : Γ => replFLower γ * replCompG γ)|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζLower :
      rLower.avg (fun γ : Γ => trunc (pairVector replFLower replCompG γ))
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hmeanLower₀ : |p.avg f - rLower.avg replFLower| ≤ ε / 8)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) - rLower.avg replCompG| ≤ ε / 8)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replFLower γ) * clamp01 (replCompG γ))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replFLower γ)))
        (rLower.avg (fun γ : Γ => clamp01 (replCompG γ)))) :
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
  exact twoMassTwoFunctionTwoSided_of_rawReplacementProduct_and_trunc_quadraticBudget
    p rUpper rLower hρ hε0 hε1 f g replFUpper replGUpper replFLower replCompG hf hg
    hrawProdUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hrawProdLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower
    hprod_budget le_rfl le_rfl hζ_nonneg hζ_budget
    hprod_budget le_rfl le_rfl hζ_nonneg hζ_budget

end FiniteProbabilityMass

end

end Invariance.Mossel
