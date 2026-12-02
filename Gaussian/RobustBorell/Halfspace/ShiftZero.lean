import Gaussian.RobustBorell.Halfspace.ToCDF
import Gaussian.Halfspace.CanonicalThresholdLinearForm
import Gaussian.CDF.Monotone
import Gaussian.CDF.Zero

/-!
# Median halfspaces have zero threshold

Under the standard Gaussian measure, a halfspace `{x | ⟨a,x⟩ ≥ b}` with `a ≠ 0` has measure `1/2`
iff `b = 0`. This lets the conclusion of Theorem 1.5 of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*, be stated as printed, with `Φ(⟨a,X⟩)` and no additive shift.

## Main results

* `GaussianHalfspace.threshold_eq_zero_of_gaussianMeasure'_halfspace_eq_half`: a nondegenerate
  halfspace of measure `1/2` has threshold `0`.
* `OneFunc.epigraphB_ofHalfspace_eq_zero_of_gaussianMeasure'_halfspace_eq_half`: the offset of
  the epigraph form of such a halfspace in `ℝⁿ⁺¹` (with `w 0 < 0`) is `0`.
* `OneFunc.cdfAffine_epigraphB_eq_zero_of_gaussianMeasure'_halfspace_eq_half`: hence the
  associated affine CDF is `Φ(⟨a,x⟩)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace GaussianHalfspace
open Gaussian.GaussianHalfspace

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- A halfspace `{x | ⟨a,x⟩ ≥ b}` with `a ≠ 0` and Gaussian measure `1/2` has `b = 0`. -/
lemma threshold_eq_zero_of_gaussianMeasure'_halfspace_eq_half
    (a : Fin n → ℝ) (b : ℝ)
    (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2)
    (hμ : gaussianMeasure' n ({x : Rn(n) | linearForm (n := n) a x ≥ b}) = (1 / 2 : ℝ)) :
    b = 0 := by
  have hσ_pos' : 0 < sigma (n := n) a := sigma_pos (n := n) (a := a) hσ_pos
  have hσ_ne : sigma (n := n) a ≠ 0 := ne_of_gt hσ_pos'
  have hmeas :=
    gaussianMeasure'_halfspace_linearForm (n := n) (a := a) (b := b) hσ_pos
  -- `1 - Φ(b/σ) = 1/2` implies `Φ(b/σ) = 1/2`, hence `b/σ = 0`, hence `b = 0`.
  have hCDF : stdNormalCDF (b / sigma (n := n) a) = (1 / 2 : ℝ) := by
    have : (1 : ℝ) - stdNormalCDF (b / sigma (n := n) a) = (1 / 2 : ℝ) := by
      simpa [hmeas] using hμ
    linarith
  have harg : b / sigma (n := n) a = 0 := by
    have := stdNormalCDF_injective (hCDF.trans stdNormalCDF_zero.symm)
    simpa using this
  have : b = 0 := by
    have := congrArg (fun z => z * sigma (n := n) a) harg
    simpa [div_eq_mul_inv, hσ_ne] using this
  exact this

end GaussianHalfspace

namespace OneFunc

/-- If `w 0 < 0` and the halfspace `{y | ⟨w,y⟩ ≥ c}` in `ℝⁿ⁺¹` has Gaussian measure `1/2`, then
the offset `epigraphB_ofHalfspace w c = c / (-w 0)` of its epigraph form is `0`. -/
lemma epigraphB_ofHalfspace_eq_zero_of_gaussianMeasure'_halfspace_eq_half
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : w 0 < 0)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ)) :
    epigraphB_ofHalfspace (n := n) w c = 0 := by
  -- First show `c = 0` from the halfspace measure.
  have hw_ne : w ≠ 0 := by
    intro hw
    have hw0' := hw0
    simp [hw] at hw0'
  have hσ_pos : 0 < ∑ i : Fin (n + 1), (w i) ^ 2 := by
    simpa [pow_two] using (sum_sq_pos_of_ne_zero (n := n + 1) w hw_ne)
  have hc0 :
      c = 0 := by
    have hlin :
        ({y : Fin (n + 1) → ℝ | GaussianHalfspace.linearForm (n := n + 1) w y ≥ c}
          : Set (Fin (n + 1) → ℝ)) =
          halfspaceSet (n := n + 1) w c := by
      ext y
      simp [GaussianHalfspace.linearForm, halfspaceSet]
    have := GaussianHalfspace.threshold_eq_zero_of_gaussianMeasure'_halfspace_eq_half (n := n + 1)
      (a := w) (b := c) hσ_pos (by simpa [hlin] using hμ)
    simpa using this
  -- `epigraphB_ofHalfspace w c = c / (-w0) = 0`.
  simp [epigraphB_ofHalfspace, hc0]

/-- Under the hypotheses of
`epigraphB_ofHalfspace_eq_zero_of_gaussianMeasure'_halfspace_eq_half`, the affine CDF attached to
the epigraph form of the halfspace has zero offset: it is `x ↦ Φ(⟨a,x⟩)` with
`a = epigraphA_ofHalfspace w`. -/
lemma cdfAffine_epigraphB_eq_zero_of_gaussianMeasure'_halfspace_eq_half
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : w 0 < 0)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ)) :
    cdfAffine (n := n)
        (epigraphA_ofHalfspace (n := n) w)
        (epigraphB_ofHalfspace (n := n) w c)
      =
    cdfAffine (n := n) (epigraphA_ofHalfspace (n := n) w) 0 := by
  have hb0 :
      epigraphB_ofHalfspace (n := n) w c = 0 :=
    epigraphB_ofHalfspace_eq_zero_of_gaussianMeasure'_halfspace_eq_half (n := n)
      (w := w) (c := c) hw0 hμ
  simp [hb0]

end OneFunc

end

end Gaussian.RobustBorell
