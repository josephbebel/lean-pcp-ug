import UniqueGames.EldanMoshkovitz.AnalyticSpecs
import UniqueGames.EldanMoshkovitz.Frame.Rotated

/-!
# `0`-homogeneous functions have the same integrals on the Gaussian and on the sphere

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), §6.2
uses "by polar integration" repeatedly, and closes the proof of Lemma 6.2 with

> Moreover, `‖f‖_{L₂(γ)} = ‖f‖_{L₂(S^{n-1})} = ‖f̃‖_{L₂(S^{n-1})}`.

Both are instances of one elementary fact, which this file proves: for a `0`-homogeneous `f`,

`∫ f dσ = ∫ f dγⁿ`   (`integral_sphereLaw_eq_integral_gaussianPi`)

because `σ = γⁿ ∘ normalizePi⁻¹` by definition (`sphereLaw`), `γⁿ`-a.e. `x ≠ 0`, and off the
origin `normalizePi x` is a positive multiple of `x`, which `f` does not see.  No change of
variables to polar coordinates is involved.

Applied to `f²` (which is `0`-homogeneous when `f` is) this gives the `L²` statement the paper
quotes.  The file also shows that a measurable `0`-homogeneous `f ∈ L²(γⁿ)` lies in `L²(σ)`
(`memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous`).

**Degenerate case.**  `n = 0` is excluded: there `γ⁰` is a Dirac mass at the empty vector, the
origin is not null, and `sphereLaw 0 = δ₀` (`sphereLaw_zero`).  The identity still holds, but
the proof uses `ae_ne_zero_gaussianPi`, which needs `0 < n`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {n : ℕ}

/-! ## Closure properties of `0`-homogeneity -/

lemma IsZeroHomogeneous.mul {f g : (Fin n → ℝ) → ℝ} (hf : IsZeroHomogeneous f)
    (hg : IsZeroHomogeneous g) : IsZeroHomogeneous (fun x => f x * g x) :=
  fun c hc x => by
    show f (c • x) * g (c • x) = f x * g x
    rw [hf c hc x, hg c hc x]

lemma IsZeroHomogeneous.pow {f : (Fin n → ℝ) → ℝ} (hf : IsZeroHomogeneous f) (j : ℕ) :
    IsZeroHomogeneous (fun x => f x ^ j) :=
  fun c hc x => by
    show f (c • x) ^ j = f x ^ j
    rw [hf c hc x]

/-! ## `f` does not see the radial normalization -/

/-- Off the origin, `normalizePi x` is a positive multiple of `x`, so a `0`-homogeneous `f`
takes the same value at both. -/
theorem IsZeroHomogeneous.comp_normalizePi {f : (Fin n → ℝ) → ℝ} (hf : IsZeroHomogeneous f)
    {x : Fin n → ℝ} (hx : x ≠ 0) : f (normalizePi x) = f x := by
  have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
  have hs : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.2 hpos
  have hc : 0 < (Real.sqrt (x ⬝ᵥ x))⁻¹ := inv_pos.2 hs
  have hnorm : normalizePi x = (Real.sqrt (x ⬝ᵥ x))⁻¹ • x := rfl
  rw [hnorm]
  exact hf _ hc x

/-! ## The two integrals agree -/

/-- **`∫ f dσ = ∫ f dγⁿ` for `0`-homogeneous `f`** (and `0 < n`) — the paper's "polar
integration", without polar coordinates.

The measurability hypothesis makes the change of variables `∫ f dσ = ∫ f ∘ normalizePi dγⁿ`
available. -/
theorem integral_sphereLaw_eq_integral_gaussianPi (hn : 0 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : IsZeroHomogeneous f) (hmeas : AEStronglyMeasurable f (sphereLaw n)) :
    ∫ x, f x ∂(sphereLaw n) = ∫ x, f x ∂(gaussianPi n) := by
  have hmap : ∫ x, f x ∂(sphereLaw n) = ∫ x, f (normalizePi x) ∂(gaussianPi n) := by
    rw [sphereLaw]
    exact integral_map measurable_normalizePi.aemeasurable hmeas
  rw [hmap]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_gaussianPi (n := n) hn] with x hx
  exact hf.comp_normalizePi hx

/-- The `L²` form quoted by Lemma 6.2: `∫ f² dσ = ∫ f² dγⁿ`, i.e.
`‖f‖_{L²(σ)} = ‖f‖_{L²(γⁿ)}`. -/
theorem integral_sq_sphereLaw_eq_integral_sq_gaussianPi (hn : 0 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : IsZeroHomogeneous f) (hmeas : AEStronglyMeasurable f (sphereLaw n)) :
    ∫ x, f x ^ 2 ∂(sphereLaw n) = ∫ x, f x ^ 2 ∂(gaussianPi n) :=
  integral_sphereLaw_eq_integral_gaussianPi hn (hf.pow 2) (hmeas.pow 2)

/-- For `0`-homogeneous `f, g` and `0 < n`, `∫ f g dσ = ∫ f g dγⁿ`.  Iterated in each variable,
this lets the bilinear forms `∫∫ f(x) f(y) K(x,y) dσ dσ` of §6.2 be read on either measure. -/
theorem integral_mul_sphereLaw_eq (hn : 0 < n) {f g : (Fin n → ℝ) → ℝ}
    (hf : IsZeroHomogeneous f) (hg : IsZeroHomogeneous g)
    (hmeas : AEStronglyMeasurable (fun x => f x * g x) (sphereLaw n)) :
    ∫ x, f x * g x ∂(sphereLaw n) = ∫ x, f x * g x ∂(gaussianPi n) :=
  integral_sphereLaw_eq_integral_gaussianPi hn (hf.mul hg) hmeas

/-! ## `L²` transport -/

/-- A measurable `0`-homogeneous function in `L²(γⁿ)` is in `L²(σ)` (for `0 < n`).  Off the
origin `f = f ∘ normalizePi`, and `σ` is the pushforward of `γⁿ` under `normalizePi`. -/
theorem memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
    {n : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi n)) (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f) :
    MemLp f 2 (sphereLaw n) := by
  have hcomp : f =ᵐ[_root_.gaussianPi n] (f ∘ normalizePi) := by
    filter_upwards [ae_ne_zero_gaussianPi (n := n) hn] with x hx
    exact (hhom.comp_normalizePi hx).symm
  have hcompLp : MemLp (f ∘ normalizePi) 2 (_root_.gaussianPi n) :=
    hf.ae_eq hcomp
  rw [sphereLaw]
  exact (memLp_map_measure_iff hfmeas.aestronglyMeasurable
    measurable_normalizePi.aemeasurable).2 hcompLp

end

end UniqueGames.EldanMoshkovitz
