import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.FDeriv.Const
import Gaussian.Measure.Basic
import Gaussian.Calculus.Gradient.Basic
import Gaussian.NoiseStability.BorellDefs

/-!
# Gaussian BV variation and perimeter (definitions and basic properties)

This file defines the coordinate divergence `divergence'`, the Gaussian divergence
`div_γ F = div F - ⟪x, F⟫`, the class `TestField` of compactly supported `C¹` vector fields with
pointwise norm at most one, and the Gaussian BV variation `gaussianVariation` of a function with
respect to `gaussianPi n`, as a supremum of Gaussian-divergence pairings over test fields. The
Gaussian perimeter `gaussianPerimeter'` of a set is the variation of its indicator.

The properties proved are invariance under a.e. equality, invariance under negation, homogeneity
`V(c f) = |c| V(f)`, and subadditivity.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-! ## Coordinate divergence -/

/--
Coordinate divergence of a vector field `F : ℝⁿ → ℝⁿ`, defined using the Fréchet derivative:

`div F (x) = ∑ i, (fderiv ℝ F x) (eᵢ) i`, where `eᵢ = Pi.single i 1`.
-/
def divergence' (F : Rn(n) → Rn(n)) (x : Rn(n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ F x (Pi.single i 1)) i

/--
Gaussian divergence of a vector field `F : ℝⁿ → ℝⁿ`:

`div_γ F (x) = div F (x) - ⟪x, F x⟫`.

This is the divergence adjoint to the gradient under `gaussianPi n`: for smooth `f` and compactly
supported `C¹` fields `F`, `∫ ⟪∇f, F⟫ dγ = -∫ f div_γ F dγ`.
-/
def gaussianDivergence (F : Rn(n) → Rn(n)) (x : Rn(n)) : ℝ :=
  divergence' (n := n) F x - ∑ i : Fin n, x i * F x i

/-! ## Test fields -/

/--
Test vector fields for the BV variation:
compactly supported `C¹` fields with pointwise norm `≤ 1`.
-/
structure TestField (n : ℕ) where
  field : Rn(n) → Rn(n)
  contDiff' : ContDiff ℝ 1 field
  hasCompactSupport' : HasCompactSupport field
  norm_le_one' : ∀ x, ‖field x‖ ≤ 1

attribute [simp] TestField.field

namespace TestField

lemma measurable (φ : TestField n) : Measurable φ.field :=
  φ.contDiff'.continuous.measurable

lemma aestronglyMeasurable (φ : TestField n) : AEStronglyMeasurable φ.field (gaussianPi n) :=
  (measurable (n := n) φ).aestronglyMeasurable

lemma norm_le_one (φ : TestField n) (x : Rn(n)) : ‖φ.field x‖ ≤ 1 :=
  φ.norm_le_one' x

end TestField

/-! ## Gaussian variation -/

/--
Gaussian BV variation of `f : ℝⁿ → ℝ`: the supremum over test fields `φ` of
`|∫ f · div_γ φ dγ|`, with values in `[0, ∞]`.
-/
def gaussianVariation (n : ℕ) (f : Rn(n) → ℝ) : ENNReal :=
  ⨆ φ : TestField n,
    ENNReal.ofReal |∫ x, f x * gaussianDivergence (n := n) φ.field x ∂(gaussianPi n)|

lemma gaussianVariation_nonneg (f : Rn(n) → ℝ) : 0 ≤ gaussianVariation n f := by
  simp only [gaussianVariation, zero_le]

lemma gaussianVariation_zero : gaussianVariation n (fun _ => (0 : ℝ)) = 0 := by
  classical
  simp only [gaussianVariation, gaussianDivergence, divergence', zero_mul, integral_zero, abs_zero,
    ENNReal.ofReal_zero, ENNReal.iSup_zero]

lemma gaussianVariation_congr_ae
    {f g : Rn(n) → ℝ} (hfg : f =ᵐ[gaussianPi n] g) :
    gaussianVariation n f = gaussianVariation n g := by
  classical
  unfold gaussianVariation
  refine iSup_congr ?_
  intro φ
  have hmul :
      (fun x => f x * gaussianDivergence (n := n) φ.field x) =ᵐ[gaussianPi n]
        fun x => g x * gaussianDivergence (n := n) φ.field x := by
    filter_upwards [hfg] with x hx
    simp only [hx]
  have hint :
      (∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n) =
        ∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n := by
    exact MeasureTheory.integral_congr_ae hmul
  simp only [hint]

lemma gaussianVariation_neg (f : Rn(n) → ℝ) :
    gaussianVariation n (fun x => -f x) = gaussianVariation n f := by
  classical
  -- For each test field, `∫ (-f) div_γ φ = -∫ f div_γ φ`.
  unfold gaussianVariation
  refine iSup_congr ?_
  intro φ
  have hfun :
      (fun x => (-f x) * gaussianDivergence (n := n) φ.field x) =
        fun x => -(f x * gaussianDivergence (n := n) φ.field x) := by
    funext x
    ring
  have hint1 :
      (∫ x, (-f x) * gaussianDivergence (n := n) φ.field x ∂gaussianPi n) =
        ∫ x, -(f x * gaussianDivergence (n := n) φ.field x) ∂gaussianPi n := by
    simp only [neg_mul]
  have hint2 :
      (∫ x, -(f x * gaussianDivergence (n := n) φ.field x) ∂gaussianPi n) =
        -∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n := by
    simpa using
      (MeasureTheory.integral_neg (μ := gaussianPi n)
        (f := fun x => f x * gaussianDivergence (n := n) φ.field x))
  simp only [neg_mul, hint2, abs_neg]

lemma gaussianVariation_smul (c : ℝ) (f : Rn(n) → ℝ) :
    gaussianVariation n (fun x => c * f x) = ENNReal.ofReal |c| * gaussianVariation n f := by
  classical
  -- For each test field, pull out `c` using `integral_smul` and `abs_mul`.
  have hterm :
      ∀ φ : TestField n,
        ENNReal.ofReal |∫ x, (c * f x) * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| =
          ENNReal.ofReal |c| *
            ENNReal.ofReal |∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| := by
    intro φ
    have hsmul :
        (fun x => (c * f x) * gaussianDivergence (n := n) φ.field x) =
          fun x => c • (f x * gaussianDivergence (n := n) φ.field x) := by
      funext x
      simp only [smul_eq_mul, mul_assoc]
    have hint :
        (∫ x, (c * f x) * gaussianDivergence (n := n) φ.field x ∂gaussianPi n) =
          c • (∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n) := by
      -- `integral_smul` does not require integrability.
      simpa [hsmul] using
        (MeasureTheory.integral_smul (μ := gaussianPi n)
          (c := c) (f := fun x => f x * gaussianDivergence (n := n) φ.field x))
    have habs :
        |∫ x, (c * f x) * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| =
          |c| * |∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| := by
      simp only [hint, smul_eq_mul, abs_mul]
    have hc : 0 ≤ |c| := abs_nonneg c
    have hI : 0 ≤ |∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| := abs_nonneg _
    simp only [habs, hc, ENNReal.ofReal_mul]
  have hrewrite :
      (fun φ : TestField n =>
          ENNReal.ofReal |∫ x, (c * f x) * gaussianDivergence (n := n) φ.field x ∂gaussianPi n|) =
        fun φ : TestField n =>
          ENNReal.ofReal |c| *
            ENNReal.ofReal |∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| := by
    funext φ
    exact hterm φ
  simp only [gaussianVariation, hrewrite, ENNReal.mul_iSup]

/-- Subadditivity of the Gaussian variation, `V(f + g) ≤ V(f) + V(g)`, when `f · div_γ φ` and
`g · div_γ φ` are integrable for every test field `φ`. -/
lemma gaussianVariation_add_le (f g : Rn(n) → ℝ)
    (hf : ∀ φ : TestField n,
      Integrable (fun x => f x * gaussianDivergence (n := n) φ.field x) (gaussianPi n))
    (hg : ∀ φ : TestField n,
      Integrable (fun x => g x * gaussianDivergence (n := n) φ.field x) (gaussianPi n)) :
    gaussianVariation n (fun x => f x + g x) ≤ gaussianVariation n f + gaussianVariation n g := by
  classical
  unfold gaussianVariation
  refine iSup_le ?_
  intro φ
  have hdistrib :
      (fun x => (f x + g x) * gaussianDivergence (n := n) φ.field x) =
        fun x => f x * gaussianDivergence (n := n) φ.field x + g x * gaussianDivergence (n := n) φ.field x := by
    funext x
    ring
  have hint :
      (∫ x, (f x + g x) * gaussianDivergence (n := n) φ.field x ∂gaussianPi n) =
        (∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n) +
          ∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n := by
    simpa [hdistrib] using
      (MeasureTheory.integral_add (μ := gaussianPi n)
        (f := fun x => f x * gaussianDivergence (n := n) φ.field x)
        (g := fun x => g x * gaussianDivergence (n := n) φ.field x)
        (hf := hf φ) (hg := hg φ))
  have habs :
      |∫ x, (f x + g x) * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| ≤
        |∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| +
          |∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| := by
    simpa [hint] using
      (abs_add_le
        (∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n)
        (∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n))
  have h0f : 0 ≤ |∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| := abs_nonneg _
  have h0g : 0 ≤ |∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| := abs_nonneg _
  have hterm_le :
      ENNReal.ofReal |∫ x, (f x + g x) * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| ≤
        ENNReal.ofReal |∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| +
          ENNReal.ofReal |∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| := by
    refine (ENNReal.ofReal_le_ofReal habs).trans ?_
    simp only [ENNReal.ofReal_add h0f h0g, le_refl]
  have hf_le :
      ENNReal.ofReal |∫ x, f x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| ≤
        ⨆ ψ : TestField n,
          ENNReal.ofReal |∫ x, f x * gaussianDivergence (n := n) ψ.field x ∂gaussianPi n| :=
    le_iSup (fun ψ : TestField n =>
      ENNReal.ofReal |∫ x, f x * gaussianDivergence (n := n) ψ.field x ∂gaussianPi n|) φ
  have hg_le :
      ENNReal.ofReal |∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| ≤
        ⨆ ψ : TestField n,
          ENNReal.ofReal |∫ x, g x * gaussianDivergence (n := n) ψ.field x ∂gaussianPi n| :=
    le_iSup (fun ψ : TestField n =>
      ENNReal.ofReal |∫ x, g x * gaussianDivergence (n := n) ψ.field x ∂gaussianPi n|) φ
  exact hterm_le.trans (add_le_add hf_le hg_le)

/-! ## Finite perimeter (as BV of an indicator) -/

/-- Gaussian perimeter of a set, defined as the Gaussian BV variation of its indicator. -/
def gaussianPerimeter' (n : ℕ) (A : Set (Rn(n))) : ENNReal :=
  gaussianVariation n (gaussianIndicator (n := n) A)

lemma gaussianPerimeter'_nonneg (A : Set (Rn(n))) : 0 ≤ gaussianPerimeter' n A :=
  gaussianVariation_nonneg (n := n) (f := gaussianIndicator (n := n) A)

/-- If the indicators of two sets agree `gaussianPi`-a.e., the sets have the same Gaussian
perimeter. -/
lemma gaussianPerimeter'_congr_ae
    {A B : Set (Rn(n))}
    (hAB : (gaussianIndicator (n := n) A) =ᵐ[gaussianPi n] gaussianIndicator (n := n) B) :
    gaussianPerimeter' n A = gaussianPerimeter' n B := by
  simpa [gaussianPerimeter'] using (gaussianVariation_congr_ae (n := n) hAB)

end

end Gaussian
