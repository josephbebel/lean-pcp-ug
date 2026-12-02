import Invariance.Mossel.MIST.Transfer.TruncationPostprocessing
import Invariance.Mossel.GaussianThreshold.Lipschitz

/-!
# From clamped replacement bounds to the finite two-function bounds

The proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of functions" (MIST,
Majority Is Stablest, in Lean names), applies the smoothed invariance theorem to replace finite
functions by Gaussian functions, clamps the replacements to `[0, 1]`, applies Borell's theorem to
the clamped replacements, and transfers the result back using product and mean error estimates.

This file proves that deterministic transfer step: the upper bound
`E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + error`, in several forms of the error hypotheses; the lower
bound, obtained by applying the upper bound to `(f, 1 - g)`; and the two-sided combination.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass
open Gaussian

variable {Ω : Type*}

/-- The two-coordinate vector `(f, 1 - g)` used to reduce lower bounds to upper bounds. -/
def complementPairVector (f g : Ω → ℝ) : Ω → Fin 2 → ℝ :=
  fun ω => ![f ω, 1 - g ω]

/-- The two-coordinate vector `(f, g)`. -/
def pairVector (f g : Ω → ℝ) : Ω → Fin 2 → ℝ :=
  fun ω => ![f ω, g ω]

/-- The pair vector `(f, g)` is `[0, 1]²`-valued when both coordinates are `[0, 1]`-valued. -/
theorem pairVector_mem_Icc
    {f g : Ω → ℝ}
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) :
    ∀ ω : Ω, ∀ i : Fin 2,
      0 ≤ pairVector f g ω i ∧ pairVector f g ω i ≤ 1 := by
  intro ω i
  fin_cases i
  · simpa [pairVector] using hf ω
  · simpa [pairVector] using hg ω

/-- The complemented pair vector `(f, 1 - g)` is `[0, 1]²`-valued when `f` and `g` are
`[0, 1]`-valued. -/
theorem complementPairVector_mem_Icc
    {f g : Ω → ℝ}
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) :
    ∀ ω : Ω, ∀ i : Fin 2,
      0 ≤ complementPairVector f g ω i ∧
        complementPairVector f g ω i ≤ 1 := by
  intro ω i
  fin_cases i
  · simpa [complementPairVector] using hf ω
  · have hgω := hg ω
    constructor <;> simp [complementPairVector] <;> linarith

/-- The Cauchy–Schwarz bound `√ζ √ζ + √ζ + √ζ` on the change of a product under clamping both
factors, when the replacement pair has expected `ζ = trunc` at most `ζ`. -/
def truncPairClampProductError (ζ : ℝ) : ℝ :=
  Real.sqrt ζ * Real.sqrt ζ + Real.sqrt ζ + Real.sqrt ζ

/-- The total error `ηprod + truncPairClampProductError ζ + (η₀ + √ζ) + (η₁ + √ζ)` of the
transfer from a raw replacement product with `ζ` bound to the finite upper bound. -/
def rawReplacementTransferError (ηprod η₀ η₁ ζ : ℝ) : ℝ :=
  ηprod + truncPairClampProductError ζ +
    (η₀ + Real.sqrt ζ) + (η₁ + Real.sqrt ζ)

variable [Fintype Ω]

/-- `stabThrMax₂ ρ · ν` is `1`-Lipschitz on `[0, 1]`, for `0 < ρ < 1` and `ν ∈ [0, 1]`. -/
theorem stabThrMax₂_lipschitz_first
    {ρ a b ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hν : 0 ≤ ν ∧ ν ≤ 1) :
    |stabThrMax₂ ρ a ν - stabThrMax₂ ρ b ν| ≤ |a - b| := by
  have hρsq : ρ ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hρ.1, hρ.2]
  have hsecond :=
    stabThrMax₂_lipschitz_second
      (ρ := ρ) (μ := ν) (a := a) (b := b) hρ hν ha hb
  have hswap :
      |stabThrMax₂ ρ a ν - stabThrMax₂ ρ b ν|
        =
      |stabThrMax₂ ρ ν a - stabThrMax₂ ρ ν b| := by
    simp only [stabThrMax₂]
    rw [borellJ_symmetric a ν ρ hρsq, borellJ_symmetric b ν ρ hρsq]
  rw [hswap]
  exact hsecond

/--
Upper transfer after the smoothed replacement step in Mossel's Theorem 6.3: if the clamped
replacements satisfy the Borell upper bound, and the finite product and the two means are within
`ηprod`, `ηf`, `ηg` of the clamped replacement product and means, then
`E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + (ηprod + ηf + ηg)`.
-/
theorem twoFunctionUpper_of_clampedReplacement
    (p : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g replF replG : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprod ηf ηg : ℝ}
    (hprod :
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => clamp01 (replF ω) * clamp01 (replG ω))| ≤ ηprod)
    (hfmean :
      |p.avg f - p.avg (fun ω : Ω => clamp01 (replF ω))| ≤ ηf)
    (hgmean :
      |p.avg g - p.avg (fun ω : Ω => clamp01 (replG ω))| ≤ ηg)
    (hclamped_upper :
      p.avg (fun ω : Ω => clamp01 (replF ω) * clamp01 (replG ω))
        ≤
      stabThrMax₂ ρ
        (p.avg (fun ω : Ω => clamp01 (replF ω)))
        (p.avg (fun ω : Ω => clamp01 (replG ω)))) :
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + (ηprod + ηf + ηg) := by
  let Fc : Ω → ℝ := fun ω => clamp01 (replF ω)
  let Gc : Ω → ℝ := fun ω => clamp01 (replG ω)
  have hFc : ∀ ω : Ω, 0 ≤ Fc ω ∧ Fc ω ≤ 1 := fun ω =>
    clamp01_mem_Icc (replF ω)
  have hGc : ∀ ω : Ω, 0 ≤ Gc ω ∧ Gc ω ≤ 1 := fun ω =>
    clamp01_mem_Icc (replG ω)
  have hfavg : 0 ≤ p.avg f ∧ p.avg f ≤ 1 :=
    avg_mem_Icc p f hf
  have hgavg : 0 ≤ p.avg g ∧ p.avg g ≤ 1 :=
    avg_mem_Icc p g hg
  have hFcavg : 0 ≤ p.avg Fc ∧ p.avg Fc ≤ 1 :=
    avg_mem_Icc p Fc hFc
  have hGcavg : 0 ≤ p.avg Gc ∧ p.avg Gc ≤ 1 :=
    avg_mem_Icc p Gc hGc
  have hsource_le :
      p.avg (fun ω : Ω => f ω * g ω)
        ≤ p.avg (fun ω : Ω => Fc ω * Gc ω) + ηprod := by
    have hle_abs :
        p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => Fc ω * Gc ω)
          ≤
        |p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => Fc ω * Gc ω)| :=
      le_abs_self _
    have hprod' :
        |p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => Fc ω * Gc ω)| ≤ ηprod := by
      simpa [Fc, Gc] using hprod
    linarith
  have hclamped_upper' :
      p.avg (fun ω : Ω => Fc ω * Gc ω)
        ≤ stabThrMax₂ ρ (p.avg Fc) (p.avg Gc) := by
    simpa [Fc, Gc] using hclamped_upper
  have hfmean' : |p.avg Fc - p.avg f| ≤ ηf := by
    rw [abs_sub_comm]
    simpa [Fc] using hfmean
  have hgmean' : |p.avg Gc - p.avg g| ≤ ηg := by
    rw [abs_sub_comm]
    simpa [Gc] using hgmean
  have hfirst_lip :=
    stabThrMax₂_lipschitz_first
      (ρ := ρ) (a := p.avg Fc) (b := p.avg f) (ν := p.avg Gc)
      hρ hFcavg hfavg hGcavg
  have hfirst :
      stabThrMax₂ ρ (p.avg Fc) (p.avg Gc)
        ≤ stabThrMax₂ ρ (p.avg f) (p.avg Gc) + ηf := by
    have hle_abs :
        stabThrMax₂ ρ (p.avg Fc) (p.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (p.avg Gc)
          ≤
        |stabThrMax₂ ρ (p.avg Fc) (p.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (p.avg Gc)| :=
      le_abs_self _
    linarith
  have hsecond_lip :=
    stabThrMax₂_lipschitz_second
      (ρ := ρ) (μ := p.avg f) (a := p.avg Gc) (b := p.avg g)
      hρ hfavg hGcavg hgavg
  have hsecond :
      stabThrMax₂ ρ (p.avg f) (p.avg Gc)
        ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ηg := by
    have hle_abs :
        stabThrMax₂ ρ (p.avg f) (p.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (p.avg g)
          ≤
        |stabThrMax₂ ρ (p.avg f) (p.avg Gc) -
            stabThrMax₂ ρ (p.avg f) (p.avg g)| :=
      le_abs_self _
    linarith
  linarith

/--
Two-coordinate upper transfer with errors in the form given by the smoothed invariance theorem
(Theorem 4.2 of Mossel's paper). The hypotheses are:
* the source vector is `[0, 1]²`-valued;
* the `χ = truncProd` expectations of source and replacement differ by at most `ηχ`;
* the replacement has expected `ζ = trunc` at most `ζ`;
* the unclamped coordinate means of source and replacement differ by at most `η₀`, `η₁`;
* the clamped replacement pair satisfies the Borell upper bound.

The conclusion is the upper bound with error `ηχ + (η₀ + √ζ) + (η₁ + √ζ)`.
-/
theorem twoFunctionUpper_of_truncBounds_clampedReplacement
    (p : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (source repl : Ω → Fin 2 → ℝ)
    (hsource : ∀ ω : Ω, ∀ i : Fin 2, 0 ≤ source ω i ∧ source ω i ≤ 1)
    {ηχ η₀ η₁ ζ : ℝ}
    (hχ :
      |p.avg (fun ω : Ω => truncProd (source ω)) -
          p.avg (fun ω : Ω => truncProd (repl ω))| ≤ ηχ)
    (hζ : p.avg (fun ω : Ω => trunc (repl ω)) ≤ ζ)
    (hmean₀ :
      |p.avg (fun ω : Ω => source ω 0) -
          p.avg (fun ω : Ω => repl ω 0)| ≤ η₀)
    (hmean₁ :
      |p.avg (fun ω : Ω => source ω 1) -
          p.avg (fun ω : Ω => repl ω 1)| ≤ η₁)
    (hclamped_upper :
      p.avg (fun ω : Ω => clamp01 (repl ω 0) * clamp01 (repl ω 1))
        ≤
      stabThrMax₂ ρ
        (p.avg (fun ω : Ω => clamp01 (repl ω 0)))
        (p.avg (fun ω : Ω => clamp01 (repl ω 1)))) :
    p.avg (fun ω : Ω => source ω 0 * source ω 1)
      ≤
    stabThrMax₂ ρ
        (p.avg (fun ω : Ω => source ω 0))
        (p.avg (fun ω : Ω => source ω 1)) +
      (ηχ + (η₀ + Real.sqrt ζ) + (η₁ + Real.sqrt ζ)) := by
  have hprodVec :=
    abs_avg_product_sub_avg_clamped_product_le_of_truncProd
      p source repl hsource hχ
  have hprod :
      |p.avg (fun ω : Ω => source ω 0 * source ω 1) -
          p.avg (fun ω : Ω => clamp01 (repl ω 0) * clamp01 (repl ω 1))| ≤ ηχ := by
    simpa [Fin.prod_univ_two] using hprodVec
  have hζ₀ :=
    abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le
      p repl 0 hζ
  have hζ₁ :=
    abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le
      p repl 1 hζ
  have hmeanClamp₀ :
      |p.avg (fun ω : Ω => source ω 0) -
          p.avg (fun ω : Ω => clamp01 (repl ω 0))|
        ≤ η₀ + Real.sqrt ζ := by
    calc
      |p.avg (fun ω : Ω => source ω 0) -
          p.avg (fun ω : Ω => clamp01 (repl ω 0))|
          =
        |(p.avg (fun ω : Ω => source ω 0) -
            p.avg (fun ω : Ω => repl ω 0)) +
          (p.avg (fun ω : Ω => repl ω 0) -
            p.avg (fun ω : Ω => clamp01 (repl ω 0)))| := by
          congr 1
          ring
      _ ≤
        |p.avg (fun ω : Ω => source ω 0) -
            p.avg (fun ω : Ω => repl ω 0)| +
          |p.avg (fun ω : Ω => repl ω 0) -
            p.avg (fun ω : Ω => clamp01 (repl ω 0))| :=
        abs_add_le _ _
      _ ≤ η₀ + Real.sqrt ζ := by
        linarith
  have hmeanClamp₁ :
      |p.avg (fun ω : Ω => source ω 1) -
          p.avg (fun ω : Ω => clamp01 (repl ω 1))|
        ≤ η₁ + Real.sqrt ζ := by
    calc
      |p.avg (fun ω : Ω => source ω 1) -
          p.avg (fun ω : Ω => clamp01 (repl ω 1))|
          =
        |(p.avg (fun ω : Ω => source ω 1) -
            p.avg (fun ω : Ω => repl ω 1)) +
          (p.avg (fun ω : Ω => repl ω 1) -
            p.avg (fun ω : Ω => clamp01 (repl ω 1)))| := by
          congr 1
          ring
      _ ≤
        |p.avg (fun ω : Ω => source ω 1) -
            p.avg (fun ω : Ω => repl ω 1)| +
          |p.avg (fun ω : Ω => repl ω 1) -
            p.avg (fun ω : Ω => clamp01 (repl ω 1))| :=
        abs_add_le _ _
      _ ≤ η₁ + Real.sqrt ζ := by
        linarith
  exact twoFunctionUpper_of_clampedReplacement
    p hρ
    (fun ω : Ω => source ω 0)
    (fun ω : Ω => source ω 1)
    (fun ω : Ω => repl ω 0)
    (fun ω : Ω => repl ω 1)
    (fun ω => hsource ω 0)
    (fun ω => hsource ω 1)
    hprod hmeanClamp₀ hmeanClamp₁ hclamped_upper

/--
Upper transfer from a raw replacement product and a `ζ` bound: if the finite product is within
`ηprod` of the raw replacement product, the replacement pair has expected vector truncation at
most `ζ`, and the means are within `η₀`, `η₁`, then Cauchy–Schwarz controls the product-clamping
and mean-clamping errors, and a Borell upper bound for the clamped replacement pair gives
`E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + rawReplacementTransferError ηprod η₀ η₁ ζ`.
-/
theorem twoFunctionUpper_of_rawReplacementProduct_and_trunc
    (p : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g replF replG : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprod η₀ η₁ ζ : ℝ}
    (hrawProd :
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => replF ω * replG ω)| ≤ ηprod)
    (hζ : p.avg (fun ω : Ω => trunc (pairVector replF replG ω)) ≤ ζ)
    (hmean₀ : |p.avg f - p.avg replF| ≤ η₀)
    (hmean₁ : |p.avg g - p.avg replG| ≤ η₁)
    (hclamped_upper :
      p.avg (fun ω : Ω => clamp01 (replF ω) * clamp01 (replG ω))
        ≤
      stabThrMax₂ ρ
        (p.avg (fun ω : Ω => clamp01 (replF ω)))
        (p.avg (fun ω : Ω => clamp01 (replG ω)))) :
    p.avg (fun ω : Ω => f ω * g ω)
      ≤
    stabThrMax₂ ρ (p.avg f) (p.avg g) +
      rawReplacementTransferError ηprod η₀ η₁ ζ := by
  have hζ₀ :=
    abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le
      p (pairVector replF replG) 0 hζ
  have hζ₁ :=
    abs_avg_coord_sub_avg_clamp01_le_sqrt_of_avg_trunc_le
      p (pairVector replF replG) 1 hζ
  have hsec₀ :
      p.secondMoment (fun ω : Ω => replF ω - clamp01 (replF ω)) ≤ ζ := by
    have hcoord :=
      secondMoment_clamp_error_le_avg_trunc p (pairVector replF replG) 0
    simpa [pairVector] using hcoord.trans hζ
  have hsec₁ :
      p.secondMoment (fun ω : Ω => replG ω - clamp01 (replG ω)) ≤ ζ := by
    have hcoord :=
      secondMoment_clamp_error_le_avg_trunc p (pairVector replF replG) 1
    simpa [pairVector] using hcoord.trans hζ
  have hclampProduct :=
    abs_avg_mul_sub_avg_clamped_mul_le_of_errorSecondMoments
      p replF replG hsec₀ hsec₁
  have hprod :
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => clamp01 (replF ω) * clamp01 (replG ω))|
        ≤ ηprod + truncPairClampProductError ζ := by
    calc
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => clamp01 (replF ω) * clamp01 (replG ω))|
          =
        |(p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => replF ω * replG ω)) +
          (p.avg (fun ω : Ω => replF ω * replG ω) -
            p.avg (fun ω : Ω => clamp01 (replF ω) * clamp01 (replG ω)))| := by
          congr 1
          ring
      _ ≤
        |p.avg (fun ω : Ω => f ω * g ω) -
            p.avg (fun ω : Ω => replF ω * replG ω)| +
          |p.avg (fun ω : Ω => replF ω * replG ω) -
            p.avg (fun ω : Ω => clamp01 (replF ω) * clamp01 (replG ω))| :=
        abs_add_le _ _
      _ ≤ ηprod + truncPairClampProductError ζ := by
        simpa [truncPairClampProductError] using add_le_add hrawProd hclampProduct
  have hmeanClamp₀ :
      |p.avg f - p.avg (fun ω : Ω => clamp01 (replF ω))|
        ≤ η₀ + Real.sqrt ζ := by
    calc
      |p.avg f - p.avg (fun ω : Ω => clamp01 (replF ω))|
          =
        |(p.avg f - p.avg replF) +
          (p.avg replF - p.avg (fun ω : Ω => clamp01 (replF ω)))| := by
          congr 1
          ring
      _ ≤ |p.avg f - p.avg replF| +
          |p.avg replF - p.avg (fun ω : Ω => clamp01 (replF ω))| :=
        abs_add_le _ _
      _ ≤ η₀ + Real.sqrt ζ := by
        simpa [pairVector] using add_le_add hmean₀ hζ₀
  have hmeanClamp₁ :
      |p.avg g - p.avg (fun ω : Ω => clamp01 (replG ω))|
        ≤ η₁ + Real.sqrt ζ := by
    calc
      |p.avg g - p.avg (fun ω : Ω => clamp01 (replG ω))|
          =
        |(p.avg g - p.avg replG) +
          (p.avg replG - p.avg (fun ω : Ω => clamp01 (replG ω)))| := by
          congr 1
          ring
      _ ≤ |p.avg g - p.avg replG| +
          |p.avg replG - p.avg (fun ω : Ω => clamp01 (replG ω))| :=
        abs_add_le _ _
      _ ≤ η₁ + Real.sqrt ζ := by
        simpa [pairVector] using add_le_add hmean₁ hζ₁
  exact twoFunctionUpper_of_clampedReplacement
    p hρ f g replF replG hf hg hprod hmeanClamp₀ hmeanClamp₁ hclamped_upper

/--
Lower two-function transfer from the corresponding upper bound for the
complemented second function.

This is the algebraic lower-bound step in Mossel's Theorem 6.3:
apply the upper theorem to `f` and `1 - g`, then rewrite
`E[f(1-g)] = E[f] - E[fg]` and
`stabThrMin₂ ρ μ ν = μ - stabThrMax₂ ρ μ (1 - ν)`.
-/
theorem twoFunctionLower_of_complementUpper
    (p : FiniteProbabilityMass Ω) {ρ ε : ℝ} (f g : Ω → ℝ)
    (hupperComp :
      p.avg (fun ω : Ω => f ω * (1 - g ω))
        ≤ stabThrMax₂ ρ (p.avg f) (p.avg (fun ω : Ω => 1 - g ω)) + ε) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) := by
  have hcompMean :
      p.avg (fun ω : Ω => 1 - g ω) = 1 - p.avg g := by
    unfold Probability.FiniteProbabilityMass.avg
    calc
      (∑ ω : Ω, p.weight ω * (1 - g ω))
          =
        ∑ ω : Ω, (p.weight ω - p.weight ω * g ω) := by
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          ring
      _ = (∑ ω : Ω, p.weight ω) -
          ∑ ω : Ω, p.weight ω * g ω := by
          rw [Finset.sum_sub_distrib]
      _ = 1 - ∑ ω : Ω, p.weight ω * g ω := by
          rw [p.total]
  have hcompProd :
      p.avg (fun ω : Ω => f ω * (1 - g ω)) =
        p.avg f - p.avg (fun ω : Ω => f ω * g ω) := by
    unfold Probability.FiniteProbabilityMass.avg
    calc
      (∑ ω : Ω, p.weight ω * (f ω * (1 - g ω)))
          =
        ∑ ω : Ω, (p.weight ω * f ω -
          p.weight ω * (f ω * g ω)) := by
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          ring
      _ = (∑ ω : Ω, p.weight ω * f ω) -
          ∑ ω : Ω, p.weight ω * (f ω * g ω) := by
          rw [Finset.sum_sub_distrib]
  rw [hcompMean, hcompProd] at hupperComp
  simp only [stabThrMin₂, stabThrMax₂] at *
  linarith

/--
Two-coordinate lower transfer, the lower-bound counterpart of
`twoFunctionUpper_of_truncBounds_clampedReplacement`: that theorem is applied to the source vector
`(f, 1 - g)` and the result is converted into a lower bound for `E[f g]`.
-/
theorem twoFunctionLower_of_complementTruncBounds_clampedReplacement
    (p : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : Ω → ℝ) (replComp : Ω → Fin 2 → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηχ η₀ η₁ ζ : ℝ}
    (hχ :
      |p.avg (fun ω : Ω => truncProd (complementPairVector f g ω)) -
          p.avg (fun ω : Ω => truncProd (replComp ω))| ≤ ηχ)
    (hζ : p.avg (fun ω : Ω => trunc (replComp ω)) ≤ ζ)
    (hmean₀ :
      |p.avg f - p.avg (fun ω : Ω => replComp ω 0)| ≤ η₀)
    (hmean₁ :
      |p.avg (fun ω : Ω => 1 - g ω) -
          p.avg (fun ω : Ω => replComp ω 1)| ≤ η₁)
    (hclamped_upper :
      p.avg (fun ω : Ω => clamp01 (replComp ω 0) * clamp01 (replComp ω 1))
        ≤
      stabThrMax₂ ρ
        (p.avg (fun ω : Ω => clamp01 (replComp ω 0)))
        (p.avg (fun ω : Ω => clamp01 (replComp ω 1)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) -
        (ηχ + (η₀ + Real.sqrt ζ) + (η₁ + Real.sqrt ζ))
      ≤ p.avg (fun ω : Ω => f ω * g ω) := by
  have hsource :
      ∀ ω : Ω, ∀ i : Fin 2,
        0 ≤ complementPairVector f g ω i ∧
          complementPairVector f g ω i ≤ 1 := by
    intro ω i
    fin_cases i
    · simpa [complementPairVector] using hf ω
    · have hgω := hg ω
      simp [complementPairVector, hgω.1, hgω.2]
  have hupper :=
    twoFunctionUpper_of_truncBounds_clampedReplacement
      p hρ (complementPairVector f g) replComp hsource
      hχ hζ hmean₀ hmean₁ hclamped_upper
  have hupperComp :
      p.avg (fun ω : Ω => f ω * (1 - g ω))
        ≤
      stabThrMax₂ ρ (p.avg f) (p.avg (fun ω : Ω => 1 - g ω)) +
        (ηχ + (η₀ + Real.sqrt ζ) + (η₁ + Real.sqrt ζ)) := by
    simpa [complementPairVector] using hupper
  exact twoFunctionLower_of_complementUpper
    p f g hupperComp

/--
Lower transfer from a raw replacement product and a `ζ` bound, the lower-bound counterpart of
`twoFunctionUpper_of_rawReplacementProduct_and_trunc`: that theorem is applied to the
complemented pair `(f, 1 - g)` and the result is rewritten as a lower bound for `E[f g]`.
-/
theorem twoFunctionLower_of_complementRawReplacementProduct_and_trunc
    (p : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g replF replCompG : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprod η₀ η₁ ζ : ℝ}
    (hrawProd :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          p.avg (fun ω : Ω => replF ω * replCompG ω)| ≤ ηprod)
    (hζ :
      p.avg (fun ω : Ω => trunc (pairVector replF replCompG ω)) ≤ ζ)
    (hmean₀ : |p.avg f - p.avg replF| ≤ η₀)
    (hmean₁ :
      |p.avg (fun ω : Ω => 1 - g ω) - p.avg replCompG| ≤ η₁)
    (hclamped_upper :
      p.avg (fun ω : Ω => clamp01 (replF ω) * clamp01 (replCompG ω))
        ≤
      stabThrMax₂ ρ
        (p.avg (fun ω : Ω => clamp01 (replF ω)))
        (p.avg (fun ω : Ω => clamp01 (replCompG ω)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) -
        rawReplacementTransferError ηprod η₀ η₁ ζ
      ≤ p.avg (fun ω : Ω => f ω * g ω) := by
  have hgcomp : ∀ ω : Ω, 0 ≤ 1 - g ω ∧ 1 - g ω ≤ 1 := by
    intro ω
    have h := hg ω
    constructor <;> linarith
  have hupper :=
    twoFunctionUpper_of_rawReplacementProduct_and_trunc
      p hρ f (fun ω : Ω => 1 - g ω) replF replCompG
      hf hgcomp hrawProd hζ hmean₀ hmean₁ hclamped_upper
  exact twoFunctionLower_of_complementUpper
    p f g hupper

/--
Two-sided transfer from raw replacement products and `ζ` bounds in Mossel's Theorem 6.3. The
upper half uses replacement data for `(f, g)`; the lower half applies the upper transfer to
`(f, 1 - g)`, as in the paper's proof.
-/
theorem twoFunctionTwoSided_of_rawReplacementProduct_and_trunc
    (p : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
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
        (p.avg (fun ω : Ω => clamp01 (replCompG ω)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) -
        rawReplacementTransferError ηprodLower η₀Lower η₁Lower ζLower
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) +
        rawReplacementTransferError ηprodUpper η₀Upper η₁Upper ζUpper := by
  constructor
  · exact twoFunctionLower_of_complementRawReplacementProduct_and_trunc
      p hρ f g replFLower replCompG hf hg
      hrawProdLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower
  · exact twoFunctionUpper_of_rawReplacementProduct_and_trunc
      p hρ f g replFUpper replGUpper hf hg
      hrawProdUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper

/--
Version of `twoFunctionTwoSided_of_rawReplacementProduct_and_trunc` with tolerance `ε`: if the
upper and the complemented-lower transfer errors `rawReplacementTransferError` are each at most
`ε`, then `stabThrMin₂ ρ E[f] E[g] - ε ≤ E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + ε`.
-/
theorem twoFunctionTwoSided_of_rawReplacementProduct_and_trunc_errorBudget
    (p : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g replFUpper replGUpper replFLower replCompG : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprodUpper η₀Upper η₁Upper ζUpper : ℝ}
    {ηprodLower η₀Lower η₁Lower ζLower ε : ℝ}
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
    (hupperBudget :
      rawReplacementTransferError ηprodUpper η₀Upper η₁Upper ζUpper ≤ ε)
    (hlowerBudget :
      rawReplacementTransferError ηprodLower η₀Lower η₁Lower ζLower ≤ ε) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  rcases twoFunctionTwoSided_of_rawReplacementProduct_and_trunc
    p hρ f g replFUpper replGUpper replFLower replCompG hf hg
    hrawProdUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hrawProdLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower with
    ⟨hlower, hupper⟩
  constructor <;> linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
