import Gaussian.Hermite.Approximants.HalfspaceGrowth

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

theorem halfspaceApprox_hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit
    (a : Fin n → ℝ) (b : ℝ) (k : ℕ)
    (i : Fin n) (α : Fin n → ℕ)
    (hgrad_L2 : MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n)) :
    hermiteCoeff (n := n) (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) α =
      Real.sqrt (α i + 1 : ℝ) *
        hermiteCoeff (n := n) (halfspaceApprox (n := n) a b k) (addUnit (n := n) α i) := by
  have hf_L2 : MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n) := by
    have hmeas : Measurable (halfspaceApprox (n := n) a b k) :=
      halfspaceApprox_measurable (n := n) (a := a) (b := b) (k := k)
    have hbound : ∀ᵐ x ∂(gaussianPi n), ‖halfspaceApprox (n := n) a b k x‖ ≤ (1 : ℝ) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      have hx0 : 0 ≤ halfspaceApprox (n := n) a b k x :=
        (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).1
      have hx1 : halfspaceApprox (n := n) a b k x ≤ 1 :=
        (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).2
      simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
    have hf_as : MeasureTheory.AEStronglyMeasurable (halfspaceApprox (n := n) a b k) (gaussianPi n) :=
      hmeas.aestronglyMeasurable
    exact MeasureTheory.MemLp.of_bound (p := (2 : ENNReal)) (μ := gaussianPi n) hf_as 1 hbound
  have hf_smooth : ContDiff ℝ 1 (halfspaceApprox (n := n) a b k) :=
    halfspaceApprox_contDiff (n := n) (a := a) (b := b) (k := k)
  have hprod_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖halfspaceApprox (n := n) a b k x * hermiteMulti (n := n) α x‖ ≤ C * (1 + ‖x‖ ^ m) :=
    halfspaceApprox_mul_hermiteMulti_has_poly_growth (n := n) (a := a) (b := b) (k := k) α
  have hprod_fderiv_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖fderiv ℝ (fun z : Rn(n) => halfspaceApprox (n := n) a b k z * hermiteMulti (n := n) α z) x‖ ≤
          C * (1 + ‖x‖ ^ m) :=
    fderiv_halfspaceApprox_mul_hermiteMulti_has_poly_growth (n := n) (a := a) (b := b) (k := k) (α := α)
  simpa using
    (Gaussian.Hermite.hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit (n := n)
      (f := halfspaceApprox (n := n) a b k) (i := i) (α := α)
      (hf_L2 := hf_L2) (hgrad_L2 := hgrad_L2) (hf_smooth := hf_smooth)
      (hprod_growth := hprod_growth) (hprod_fderiv_growth := hprod_fderiv_growth))


end BV

end

end Gaussian
