import Gaussian.Hermite.Approximants.SuperlevelGrowth

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

theorem superlevelApprox_hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (i : Fin n) (α : Fin n → ℕ)
    (hgrad_L2 : MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) u t k) x i) 2 (gaussianPi n)) :
    hermiteCoeff (n := n) (fun x => gradient' (superlevelApprox (n := n) u t k) x i) α =
      Real.sqrt (α i + 1 : ℝ) *
        hermiteCoeff (n := n) (superlevelApprox (n := n) u t k) (addUnit (n := n) α i) := by
  -- `superlevelApprox` is bounded, hence in `L²(γ)`.
  have hf_L2 : MeasureTheory.MemLp (superlevelApprox (n := n) u t k) 2 (gaussianPi n) := by
    have hmeas : Measurable (superlevelApprox (n := n) u t k) :=
      superlevelApprox_measurable (n := n) (u := u) (t := t) (k := k) hu_smooth
    have hbound : ∀ᵐ x ∂(gaussianPi n), ‖superlevelApprox (n := n) u t k x‖ ≤ (1 : ℝ) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      have hx0 : 0 ≤ superlevelApprox (n := n) u t k x :=
        (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).1
      have hx1 : superlevelApprox (n := n) u t k x ≤ 1 :=
        (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).2
      simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
    -- `gaussianPi n` is a probability measure, hence finite.
    have hf_as : MeasureTheory.AEStronglyMeasurable (superlevelApprox (n := n) u t k) (gaussianPi n) :=
      hmeas.aestronglyMeasurable
    exact MeasureTheory.MemLp.of_bound (p := (2 : ENNReal)) (μ := gaussianPi n) hf_as 1 hbound
  have hf_smooth : ContDiff ℝ 1 (superlevelApprox (n := n) u t k) :=
    superlevelApprox_contDiff (n := n) (u := u) (t := t) (k := k) hu_smooth
  have hprod_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖superlevelApprox (n := n) u t k x * hermiteMulti (n := n) α x‖ ≤ C * (1 + ‖x‖ ^ m) :=
    superlevelApprox_mul_hermiteMulti_has_poly_growth (n := n) (u := u) (t := t) (k := k) α
  have hprod_fderiv_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖fderiv ℝ (fun z : Rn(n) => superlevelApprox (n := n) u t k z * hermiteMulti (n := n) α z) x‖ ≤
          C * (1 + ‖x‖ ^ m) :=
    fderiv_superlevelApprox_mul_hermiteMulti_has_poly_growth_of_grad_has_poly_growth (n := n)
      (u := u) (t := t) (k := k) (α := α) (hu_smooth := hu_smooth) hu_grad_growth
  simpa using
    (Gaussian.Hermite.hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit (n := n)
      (f := superlevelApprox (n := n) u t k) (i := i) (α := α)
      (hf_L2 := hf_L2) (hgrad_L2 := hgrad_L2) (hf_smooth := hf_smooth)
      (hprod_growth := hprod_growth) (hprod_fderiv_growth := hprod_fderiv_growth))

end BV

end

end Gaussian
